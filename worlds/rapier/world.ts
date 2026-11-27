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
import { regionDistance } from '../../src/performer/kit.ts';
import type { Region } from '../../src/performer/port.ts';
import type { Vec3 } from '../../src/util/vec.ts';

await RAPIER.init();

/** Integrity in J per m^3 of crate volume. */
export const INTEGRITY_PER_M3 = 2e4;
/** Crates smaller than this (half-extent, m) crumble instead of shattering. */
const MIN_HALF = 0.06;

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
  region: Region;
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

  constructor() {
    this.engine = new RAPIER.World({ x: 0, y: 0, z: -this.g });
    this.engine.createCollider(RAPIER.ColliderDesc.cuboid(60, 60, 0.5).setTranslation(0, 0, -0.5).setFriction(0.8));
  }

  addBox(pos: Vec3, half: number, density = 600, vel: Vec3 = [0, 0, 0]): Body {
    const rb = this.engine.createRigidBody(RAPIER.RigidBodyDesc.dynamic().setTranslation(pos[0], pos[1], pos[2]).setLinvel(vel[0], vel[1], vel[2]).setCcdEnabled(true));
    this.engine.createCollider(RAPIER.ColliderDesc.cuboid(half, half, half).setDensity(density).setFriction(0.7), rb);
    return this.track(rb, 'box', half, INTEGRITY_PER_M3 * (2 * half) ** 3);
  }

  addBall(pos: Vec3, radius: number, density = 900): Body {
    const rb = this.engine.createRigidBody(RAPIER.RigidBodyDesc.dynamic().setTranslation(pos[0], pos[1], pos[2]).setCcdEnabled(true));
    this.engine.createCollider(RAPIER.ColliderDesc.ball(radius).setDensity(density).setFriction(0.5).setRestitution(0.3), rb);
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

  step(dt: number): void {
    if (!(dt > 0)) return;
    for (const b of this.live()) {
      let f = 1;
      for (const z of this.zones) if (regionDistance(z.region, this.pos(b)) >= 0) f *= z.factor;
      if (b.rb.gravityScale() !== f) b.rb.setGravityScale(f, true);
    }
    this.engine.timestep = dt;
    this.engine.step();
    this.stale = false;
  }

  /** Rapier's scene queries see new or removed colliders only after a step; a zero-length step refreshes them without moving anything. */
  syncQueries(): void {
    if (!this.stale) return;
    this.engine.timestep = 0;
    this.engine.step();
    this.stale = false;
  }

  addZone(region: Region, factor: number): number {
    const id = this.nextId++;
    this.zones.push({ id, region, factor });
    return id;
  }

  removeZone(id: number): void {
    this.zones = this.zones.filter((z) => z.id !== id);
  }

  /** Release the engine's WASM memory. */
  dispose(): void {
    this.engine.free();
  }
}
