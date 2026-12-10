/**
 * (e) A world built on a real third-party physics engine: Rapier 3D (WASM). Crates and balls are
 * Rapier rigid bodies with their own collision pipeline, so contacts, stacking and toppling come
 * from the engine, not from OGMR. The world adds only what the engine lacks:
 * - structural integrity per body: a crate whose integrity runs out shatters into eight half-size
 *   crates (below a minimum size it crumbles to nothing);
 * - gravity zones, realised through Rapier's per-body gravity scale.
 * z is up. Rapier computes in 32-bit floats; it is deterministic for the same inputs on one platform.
 */
import RAPIER from '@dimforge/rapier3d-compat';
import { type Hit, type SpatialRegion } from '../../kits/spatial.ts';
import { shapeDistance } from '../../kits/physical-shapes.ts';
import type { Vec3 } from '../../kits/vec.ts';

await RAPIER.init();

/** Integrity in J per m^3 of crate volume. */
export const INTEGRITY_PER_M3 = 2e4;
/** Crates smaller than this (half-extent, m) crumble instead of shattering. */
const MIN_HALF = 0.06;

/** Collision groups (membership << 16 | filter): projectiles meet only the ground physically. */
const GROUND_GROUPS = (0x0001 << 16) | 0xffff;
const BODY_GROUPS = (0x0002 << 16) | 0xffff;
const PROJECTILE_GROUPS = (0x0004 << 16) | 0x0001;
const IDENTITY = { x: 0, y: 0, z: 0, w: 1 };

export interface Projectile {
  id: number;
  rb: RAPIER.RigidBody;
  collider: RAPIER.Collider;
  radius: number;
  /** Gravity scale requested for the projectile (zones multiply it). */
  baseGravity: number;
  prev: Vec3;
  /** Contacts since the adapter last read them. */
  contacts: Hit[];
  /** Bodies already struck (each is reported once). */
  struck: Set<number>;
}

export interface Body {
  id: number;
  rb: RAPIER.RigidBody;
  shape: 'box' | 'ball';
  /** Half-extent (box) or radius (ball), m. */
  size: number;
  integrity: number;
  alive: boolean;
}

interface Zone {
  id: number;
  region: SpatialRegion;
  factor: number;
}

export class RapierWorld {
  readonly g = 9.81;
  readonly engine: RAPIER.World;
  readonly bodies: Body[] = [];
  zones: Zone[] = [];
  shattered = 0;
  crumbled = 0;
  private nextId = 1;
  /** Bodies were added or removed since the engine last updated its scene queries. */
  private stale = true;
  readonly projectiles = new Map<number, Projectile>();
  private readonly byCollider = new Map<number, Projectile>();
  private readonly events = new RAPIER.EventQueue(true);
  /** Length of the last step, for velocity changes the adapter applies between steps. */
  lastDt = 1 / 30;

  constructor() {
    this.engine = new RAPIER.World({ x: 0, y: 0, z: -this.g });
    this.engine.createCollider(RAPIER.ColliderDesc.cuboid(60, 60, 0.5).setTranslation(0, 0, -0.5).setFriction(0.8).setCollisionGroups(GROUND_GROUPS));
  }

  addBox(pos: Vec3, half: number, density = 600, vel: Vec3 = [0, 0, 0]): Body {
    const rb = this.engine.createRigidBody(RAPIER.RigidBodyDesc.dynamic().setTranslation(pos[0], pos[1], pos[2]).setLinvel(vel[0], vel[1], vel[2]).setCcdEnabled(true));
    this.engine.createCollider(RAPIER.ColliderDesc.cuboid(half, half, half).setDensity(density).setFriction(0.7).setCollisionGroups(BODY_GROUPS), rb);
    return this.track(rb, 'box', half, INTEGRITY_PER_M3 * (2 * half) ** 3);
  }

  addBall(pos: Vec3, radius: number, density = 900): Body {
    const rb = this.engine.createRigidBody(RAPIER.RigidBodyDesc.dynamic().setTranslation(pos[0], pos[1], pos[2]).setCcdEnabled(true));
    this.engine.createCollider(RAPIER.ColliderDesc.ball(radius).setDensity(density).setFriction(0.5).setRestitution(0.3).setCollisionGroups(BODY_GROUPS), rb);
    return this.track(rb, 'ball', radius, Infinity);
  }

  private track(rb: RAPIER.RigidBody, shape: Body['shape'], size: number, integrity: number): Body {
    const b: Body = { id: this.nextId++, rb, shape, size, integrity, alive: true };
    rb.userData = b.id;
    this.stale = true;
    this.bodies.push(b);
    return b;
  }

  live(): Body[] {
    return this.bodies.filter((b) => b.alive);
  }

  pos(b: Body): Vec3 {
    const t = b.rb.translation();
    return [t.x, t.y, t.z];
  }

  vel(b: Body): Vec3 {
    const v = b.rb.linvel();
    return [v.x, v.y, v.z];
  }

  isProjectile(collider: RAPIER.Collider): boolean {
    return this.byCollider.has(collider.handle);
  }

  bodyOf(collider: RAPIER.Collider): Body | undefined {
    const id = collider.parent()?.userData;
    return this.bodies.find((b) => b.alive && b.id === id);
  }

  /** Reduce integrity; a crate that runs out shatters (or crumbles) immediately. */
  damage(b: Body, joules: number): void {
    if (!b.alive || b.shape !== 'box') return;
    b.integrity -= joules;
    if (b.integrity > 0) return;
    const p = this.pos(b);
    const v = this.vel(b);
    this.remove(b);
    const h = b.size / 2;
    if (h < MIN_HALF) {
      this.crumbled++;
      return;
    }
    this.shattered++;
    for (const sx of [-1, 1]) for (const sy of [-1, 1]) for (const sz of [-1, 1]) {
      this.addBox([p[0] + sx * h, p[1] + sy * h, p[2] + sz * h], h * 0.98, 600, [v[0] + sx, v[1] + sy, v[2] + sz]);
    }
  }

  private remove(b: Body): void {
    b.alive = false;
    this.engine.removeRigidBody(b.rb);
    this.stale = true;
  }

  // ---- projectiles (carriers) -----------------------------------------------------------

  /**
   * A projectile is a real Rapier ball. Its collider meets only the ground, so it bounces with its
   * own restitution and gravity. Bodies are detected by sweeping its motion each step, so fast
   * projectiles cannot tunnel through crates, and the Performer decides whether they pierce.
   */
  launch(pos: Vec3, vel: Vec3, radius: number, gravityScale: number, restitution: number, damping: number): Projectile {
    const rb = this.engine.createRigidBody(
      RAPIER.RigidBodyDesc.dynamic().setTranslation(pos[0], pos[1], pos[2]).setLinvel(vel[0], vel[1], vel[2]).setCcdEnabled(true).setLinearDamping(damping).setGravityScale(gravityScale),
    );
    const collider = this.engine.createCollider(
      RAPIER.ColliderDesc.ball(radius).setDensity(200).setFriction(0).setRestitution(restitution).setRestitutionCombineRule(RAPIER.CoefficientCombineRule.Max)
        .setCollisionGroups(PROJECTILE_GROUPS).setActiveEvents(RAPIER.ActiveEvents.COLLISION_EVENTS),
      rb,
    );
    const p: Projectile = { id: this.nextId++, rb, collider, radius, baseGravity: gravityScale, prev: [...pos], contacts: [], struck: new Set() };
    this.projectiles.set(p.id, p);
    this.byCollider.set(collider.handle, p);
    return p;
  }

  release(id: number): void {
    const p = this.projectiles.get(id);
    if (!p) return;
    this.byCollider.delete(p.collider.handle);
    this.projectiles.delete(id);
    this.engine.removeRigidBody(p.rb);
  }

  step(dt: number): void {
    if (!(dt > 0)) return;
    const scaleAt = (at: Vec3): number => this.zones.reduce((f, z) => (shapeDistance(z.region, at) >= 0 ? f * z.factor : f), 1);
    for (const b of this.live()) {
      const f = scaleAt(this.pos(b));
      if (b.rb.gravityScale() !== f) b.rb.setGravityScale(f, true);
    }
    for (const p of this.projectiles.values()) {
      const t = p.rb.translation();
      p.prev = [t.x, t.y, t.z];
      const f = p.baseGravity * scaleAt(p.prev);
      if (p.rb.gravityScale() !== f) p.rb.setGravityScale(f, true);
    }
    this.lastDt = dt;
    this.engine.timestep = dt;
    this.engine.step(this.events);
    this.stale = false;
    // Ground contacts: the engine's own collision events (the bounce itself is physical).
    this.events.drainCollisionEvents((h1, h2, started) => {
      if (!started) return;
      const p = this.byCollider.get(h1) ?? this.byCollider.get(h2);
      if (!p) return;
      const t = p.rb.translation();
      p.contacts.push({ point: [t.x, t.y, t.z - p.radius], normal: [0, 0, 1], t: 1, kind: 'surface' });
    });
    // Body contacts: sweep each projectile's motion this step against crates and balls.
    this.syncQueries();
    for (const p of this.projectiles.values()) {
      const t = p.rb.translation();
      const to: Vec3 = [t.x, t.y, t.z];
      const d = { x: to[0] - p.prev[0], y: to[1] - p.prev[1], z: to[2] - p.prev[2] };
      if (Math.hypot(d.x, d.y, d.z) > 1e-9) {
        const hit = this.engine.castShape({ x: p.prev[0], y: p.prev[1], z: p.prev[2] }, IDENTITY, d, new RAPIER.Ball(p.radius), 0, 1, true, undefined, undefined, undefined, p.rb, (c) => {
          const b = this.bodyOf(c);
          return b !== undefined && !p.struck.has(b.id);
        });
        const b = hit ? this.bodyOf(hit.collider) : undefined;
        if (hit && b) {
          p.struck.add(b.id);
          p.contacts.push({ point: [hit.witness1.x, hit.witness1.y, hit.witness1.z], normal: [hit.normal1.x, hit.normal1.y, hit.normal1.z], t: hit.time_of_impact, kind: 'body', id: b.id });
        }
      }
    }
  }

  /** Rapier's scene queries see new or removed colliders only after a step; a zero-length step refreshes them without moving anything. */
  syncQueries(): void {
    if (!this.stale) return;
    this.engine.timestep = 0;
    this.engine.step();
    this.stale = false;
  }

  addZone(region: SpatialRegion, factor: number): number {
    const id = this.nextId++;
    this.zones.push({ id, region, factor });
    return id;
  }

  moveZone(id: number, center: Vec3): void {
    const z = this.zones.find((x) => x.id === id);
    if (z) z.region = { ...z.region, center: [...center] };
  }

  removeZone(id: number): void {
    this.zones = this.zones.filter((z) => z.id !== id);
  }

  /** Release the engine's WASM memory. */
  dispose(): void {
    this.events.free();
    this.engine.free();
  }
}
