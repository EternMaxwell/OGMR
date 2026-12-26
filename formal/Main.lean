import OGMR
import OGMR.Runtime.Examples

/-!
  # Main — Executable OGMR v0.9.0 Formally Verified Reference Oracle & Differential CLI

  Modes:
  - `ogmr_verify` (no args): executes all 7 verified `@[ogmr_example]` scenario assertions.
  - `ogmr_verify --eval`: strict batch differential oracle reading Lexicon/Graph/Adapter/Tick
    cases from stdin, rejecting malformed fixtures with `ERR_PARSE`, executing the verified
    Lean 4 `stepRunCore`/`wakeChannelCore`/`cancelRunCore` engine, and printing exact rational
    per-measure ledgers plus full ordered per-event traces (including channel ordinal, dt,
    budget, topologyBandwidth, close reason, and interleaved diagnostics).
-/

open OGMR
open OGMR.Examples

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ORACLE ASSERTION FAILED: {label}"

/-! ## Strict Batch Differential Oracle (`--eval`) -/

namespace DiffOracle

structure InRule where
  effB        : Bandwidth Rat := .infinite
  supply      : Rat := 0
  supplyFrac  : Bool := false
  closeOnStep : Nat := 0

structure OutRule where
  conceptIdx  : Int := -1
  effB        : Bandwidth Rat := .infinite
  cons        : Rat := 0
  consFrac    : Bool := false
  closeOnOpen : Bool := false
  closeOnStep : Nat := 0
  matchCount  : Nat := 0
  matchGain   : Rat := 0

structure TraceWorld where
  openCount    : Nat := 0
  stepCount    : Nat := 0
  closeCount   : Nat := 0
  diagCount    : Nat := 0
  diag0        : Nat := 0
  diag1        : Nat := 0
  diag2        : Nat := 0
  diag3        : Nat := 0
  diag4        : Nat := 0
  outBudgetSum : Rat := 0
  dtSum        : Rat := 0
  trace        : List String := []
  inHandles    : List ChannelHandle := []
  outHandles   : List ChannelHandle := []
  chOrd        : List (Nat × Nat) := []
  nextOrd      : Nat := 0
  chSteps      : List (Nat × Nat) := []

private def closeReasonNum : CloseReason → Nat
  | .depleted  => 0
  | .byWorld   => 1
  | .cancelled => 2

private def diagCodeNum : DiagnosticCode → Nat
  | .bandwidthClamped   => 1
  | .suppliedClamped    => 2
  | .consumedClamped    => 3
  | .matchGainClamped   => 4
  | .activationLimitHit => 5

private def unhandledKeyNode : UnhandledKey → Nat
  | .nodeLeak v         => v
  | .convLoss v _ _ _   => v
  | .matchSpill v _ _   => v
  | .restSpill v _      => v
  | .routerSpill v _    => v

private def surfaceNodeIdx (nV coreIdx : Nat) : Nat :=
  if coreIdx < nV then coreIdx else coreIdx - nV

private def ratExactStr (q : Rat) : String :=
  s!"{q.num}/{q.den}"

private def bwExactStr : Bandwidth Rat → String
  | .infinite => "INF"
  | .finite q => ratExactStr q

private def getChMap (xs : List (Nat × Nat)) (slot : Nat) : Nat :=
  match xs.find? (fun p => p.1 == slot) with
  | some p => p.2
  | none   => 0

private def incChStep (xs : List (Nat × Nat)) (slot : Nat) : List (Nat × Nat) :=
  let rec go : List (Nat × Nat) → List (Nat × Nat)
    | [] => [(slot, 1)]
    | (k, v) :: rest => if k == slot then (k, v + 1) :: rest else (k, v) :: go rest
  go xs

private def findOutRule (rules : List OutRule) (cIdx : Nat) : OutRule :=
  match rules.find? (fun r => r.conceptIdx == Int.ofNat cIdx) with
  | some r => r
  | none =>
    match rules.find? (fun r => r.conceptIdx < 0) with
    | some r => r
    | none   => {}

private def mkAdapter (nM nC : Nat) (inR : InRule) (outRs : List OutRule) :
    Adapter nM nC TraceWorld Nat where
  openChannel := fun w info =>
    let ord := w.nextOrd
    let w0 := { w with
      openCount := w.openCount + 1
      chOrd := (info.channel.slotId, ord) :: w.chOrd
      nextOrd := ord + 1 }
    let tb := bwExactStr info.topologyBandwidth
    match info.direction, info.conceptId with
    | .inp, _ =>
      let ev := s!"O:{ord}:I:{info.measureId.val}:-1:{tb}"
      let w' := { w0 with trace := w0.trace ++ [ev], inHandles := w0.inHandles ++ [info.channel] }
      (w', { effectiveB := inR.effB })
    | .out, some c =>
      let r := findOutRule outRs c.val
      let ev := s!"O:{ord}:O:{info.measureId.val}:{c.val}:{tb}"
      let w' := { w0 with trace := w0.trace ++ [ev], outHandles := w0.outHandles ++ [info.channel] }
      (w', { effectiveB := r.effB, shouldClose := r.closeOnOpen })
    | .out, none =>
      let ev := s!"O:{ord}:U:{info.measureId.val}:-1:{tb}"
      let w' := { w0 with trace := w0.trace ++ [ev] }
      (w', {})
  stepChannel := fun w info =>
    let ord := getChMap w.chOrd info.channel.slotId
    let stepNum := getChMap w.chSteps info.channel.slotId + 1
    let dtS := ratExactStr info.dTau
    let bS := bwExactStr info.budget
    let ev := match info.direction, info.conceptId with
      | .inp, _      => s!"S:{ord}:I:{info.measureId.val}:-1:{dtS}:{bS}"
      | .out, some c => s!"S:{ord}:O:{info.measureId.val}:{c.val}:{dtS}:{bS}"
      | .out, none   => s!"S:{ord}:U:{info.measureId.val}:-1:{dtS}:{bS}"
    let bAdd := match info.direction with
      | .out => info.finiteBudget
      | .inp => 0
    let w' := { w with
      stepCount := w.stepCount + 1
      outBudgetSum := w.outBudgetSum + bAdd
      dtSum := w.dtSum + info.dTau
      trace := w.trace ++ [ev]
      chSteps := incChStep w.chSteps info.channel.slotId }
    match info.direction, info.conceptId with
    | .inp, _ =>
      let amt :=
        if inR.supplyFrac then
          match info.budget with
          | .finite b => b * inR.supply
          | .infinite => inR.supply
        else
          inR.supply
      let doClose := inR.closeOnStep > 0 && stepNum >= inR.closeOnStep
      (w', { amount := amt, shouldClose := doClose })
    | .out, some c =>
      let r := findOutRule outRs c.val
      let b := info.finiteBudget
      let amt := if r.consFrac then b * r.cons else r.cons
      let doClose := r.closeOnStep > 0 && stepNum >= r.closeOnStep
      let ms := (List.range r.matchCount).map fun k =>
        { hitLocus := stepNum * 100 + k + 1, gain := r.matchGain }
      (w', { amount := amt, matchList := ms, shouldClose := doClose })
    | .out, none =>
      (w', {})
  closeChannel := fun w info =>
    let ord := getChMap w.chOrd info.channel.slotId
    let rNum := closeReasonNum info.reason
    let ev := match info.direction, info.conceptId with
      | .inp, _      => s!"C:{ord}:I:{info.measureId.val}:-1:{rNum}"
      | .out, some c => s!"C:{ord}:O:{info.measureId.val}:{c.val}:{rNum}"
      | .out, none   => s!"C:{ord}:U:{info.measureId.val}:-1:{rNum}"
    { w with closeCount := w.closeCount + 1, trace := w.trace ++ [ev] }
  mergeLoci := fun w ps => (w, maxWeightLocus 0 ps)
  onDiagnostic := fun w d =>
    let cNum := diagCodeNum d.code
    let w' := { w with
      diagCount := w.diagCount + 1
      trace := w.trace ++ [s!"D:{cNum}"] }
    match d.code with
    | .bandwidthClamped   => { w' with diag0 := w'.diag0 + 1 }
    | .suppliedClamped    => { w' with diag1 := w'.diag1 + 1 }
    | .consumedClamped    => { w' with diag2 := w'.diag2 + 1 }
    | .matchGainClamped   => { w' with diag3 := w'.diag3 + 1 }
    | .activationLimitHit => { w' with diag4 := w'.diag4 + 1 }

private def parseIntStrict (s : String) : Except String Int :=
  match s.toInt? with
  | some v => .ok v
  | none   => .error s!"bad_int:{s}"

private def parseNatStrict (s : String) : Except String Nat :=
  match s.toNat? with
  | some v => .ok v
  | none   => .error s!"bad_nat:{s}"

private def parseRatStrict (numS denS : String) : Except String Rat := do
  let n ← parseIntStrict numS
  let d ← parseNatStrict denS
  if d == 0 then
    .error s!"zero_den:{numS}/{denS}"
  else
    .ok (Rat.divInt n d)

private def parseBwTokens : List String → Except String (Bandwidth Rat × List String)
  | "INF" :: rest => .ok (.infinite, rest)
  | numS :: denS :: rest => do
    let q ← parseRatStrict numS denS
    if q < 0 then
      .error s!"neg_bw:{numS}/{denS}"
    else
      .ok (.finite q, rest)
  | _ => .error "missing_bw"

private inductive Action where
  | step (dt : Rat)
  | wakeIn (idx : Nat)
  | wakeOut (idx : Nat)
  | cancel

private def statusNum : RunStatus → Nat
  | .finished  => 0
  | .active    => 1
  | .cancelled => 2

private def parseAndRunCase (caseId : String) (lines : List String) : Except String String := do
  let mut sawLex := false
  let mut sawGraph := false
  let mut nM : Nat := 0
  let mut nC : Nat := 0
  let mut nV : Nat := 0
  let mut conceptsRaw : Array (Int × Nat) := #[]
  let mut convsRaw : Array (Nat × Nat × Rat × Rat) := #[]
  let mut nodesRaw : Array (Nat × Int × Rat × Rat) := #[]
  let mut edgesRaw : Array (Nat × Nat × Int × Rat × Bandwidth Rat) := #[]
  let mut cfg : RunConfig := {}
  let mut inRule : InRule := {}
  let mut outRules : List OutRule := []
  let mut actions : List Action := []

  for raw in lines do
    let toks := (raw.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
    match toks with
    | ["LEX", mS, cS] =>
      if sawLex then throw "duplicate_lex"
      nM ← parseNatStrict mS
      nC ← parseNatStrict cS
      sawLex := true
    | ["CONCEPT", bS, pS] =>
      let b ← parseIntStrict bS
      if b < -1 then throw s!"bad_concept_measure:{b}"
      let p ← parseNatStrict pS
      conceptsRaw := conceptsRaw.push (b, p)
    | ["CONV", uS, vS, rN, rD, lN, lD] =>
      let u ← parseNatStrict uS
      let v ← parseNatStrict vS
      let r ← parseRatStrict rN rD
      let l ← parseRatStrict lN lD
      convsRaw := convsRaw.push (u, v, r, l)
    | ["GRAPH", vS] =>
      if sawGraph then throw "duplicate_graph"
      nV ← parseNatStrict vS
      sawGraph := true
    | ["NODE", mS, cS, thN, thD, lkN, lkD] =>
      let m ← parseNatStrict mS
      let c ← parseIntStrict cS
      if c < -1 then throw s!"bad_node_concept:{c}"
      let th ← parseRatStrict thN thD
      let lk ← parseRatStrict lkN lkD
      nodesRaw := nodesRaw.push (m, c, th, lk)
    | "EDGE" :: uS :: vS :: exS :: wN :: wD :: bwToks =>
      let u ← parseNatStrict uS
      let v ← parseNatStrict vS
      let ex ← parseIntStrict exS
      if ex < -1 || ex > 2 then throw s!"bad_exit:{ex}"
      let w ← parseRatStrict wN wD
      let (bw, rem) ← parseBwTokens bwToks
      if !rem.isEmpty then throw "trailing_edge_tokens"
      edgesRaw := edgesRaw.push (u, v, ex, w, bw)
    | ["CFG", smS, maS, eN, eD] =>
      let sm ← parseNatStrict smS
      if sm > 1 then throw s!"bad_step_mode:{sm}"
      let ma ← parseNatStrict maS
      let eps ← parseRatStrict eN eD
      if eps < 0 then throw "neg_quantum_epsilon"
      cfg := {
        stepMode := if sm == 1 then .exactSubstep else .fixed
        maxActivationsPerStep := ma
        quantumEpsilon := eps
      }
    | "IN_RULE" :: rest =>
      let (effB, rem) ← parseBwTokens rest
      match rem with
      | [sN, sD, sfS, clS] =>
        let sup ← parseRatStrict sN sD
        let sf ← parseNatStrict sfS
        if sf > 1 then throw s!"bad_bool:{sf}"
        let cl ← parseNatStrict clS
        inRule := { effB := effB, supply := sup, supplyFrac := sf != 0, closeOnStep := cl }
      | _ => throw "bad_in_rule"
    | "OUT_RULE" :: cS :: rest =>
      let cIdx ← parseIntStrict cS
      if cIdx < -1 then throw s!"bad_out_rule_concept:{cIdx}"
      let (effB, rem) ← parseBwTokens rest
      match rem with
      | [kN, kD, kfS, coS, csS, mcS, mgN, mgD] =>
        let k ← parseRatStrict kN kD
        let kf ← parseNatStrict kfS
        if kf > 1 then throw s!"bad_bool:{kf}"
        let co ← parseNatStrict coS
        if co > 1 then throw s!"bad_bool:{co}"
        let cs ← parseNatStrict csS
        let mc ← parseNatStrict mcS
        let mg ← parseRatStrict mgN mgD
        outRules := outRules ++ [{
          conceptIdx := cIdx, effB := effB, cons := k, consFrac := kf != 0,
          closeOnOpen := co != 0, closeOnStep := cs, matchCount := mc, matchGain := mg
        }]
      | _ => throw "bad_out_rule"
    | ["STEP", dtN, dtD] =>
      let dt ← parseRatStrict dtN dtD
      if dt < 0 then throw "neg_dt"
      actions := actions ++ [.step dt]
    | ["WAKE_IN", idxS] =>
      let idx ← parseNatStrict idxS
      actions := actions ++ [.wakeIn idx]
    | ["WAKE_OUT", idxS] =>
      let idx ← parseNatStrict idxS
      actions := actions ++ [.wakeOut idx]
    | ["CANCEL"] =>
      actions := actions ++ [.cancel]
    | _ => throw s!"unknown_line:{raw}"

  if !sawLex then throw "missing_lex"
  if conceptsRaw.size != nC then throw s!"concept_count_mismatch:{conceptsRaw.size}!={nC}"
  if sawGraph && nodesRaw.size != nV then throw s!"node_count_mismatch:{nodesRaw.size}!={nV}"

  for (bM, _) in conceptsRaw do
    if bM >= 0 && bM.toNat >= nM then throw s!"concept_measure_oob:{bM}"
  for (u, v, _, _) in convsRaw do
    if u >= nM || v >= nM then throw s!"conv_measure_oob:{u},{v}"
  for (mIdx, cIdx, _, _) in nodesRaw do
    if mIdx >= nM then throw s!"node_measure_oob:{mIdx}"
    if cIdx >= 0 && cIdx.toNat >= nC then throw s!"node_concept_oob:{cIdx}"
  for (u, v, _, _, _) in edgesRaw do
    if u >= nV || v >= nV then throw s!"edge_node_oob:{u},{v}"
  for r in outRules do
    if r.conceptIdx >= 0 && r.conceptIdx.toNat >= nC then
      throw s!"out_rule_concept_oob:{r.conceptIdx}"

  if hM : nM == 0 then
    let lex0 : Lexicon 0 nC := {
      measureNames := fun mi => Fin.elim0 mi
      converts := []
      concepts := fun ci =>
        let (_, nP) := conceptsRaw[ci.val]?.getD (-1, 0)
        { name := s!"c{ci.val}", measure := none, params := List.replicate nP {} }
    }
    match compileLexicon lex0 with
    | none => return s!"RES {caseId} ERR_LEX"
    | some _ =>
      if !sawGraph then
        return s!"RES {caseId} OK status=0 opens=0 steps=0 closes=0 diags=0 d0=0 d1=0 d2=0 d3=0 d4=0 bsum=0/1 dtsum=0/1 woken=- wokennodes=- actev=0 chnodes=- trace=- | "
      else return s!"RES {caseId} ERR_GRAPH"
  else
    have hmPos : 0 < nM := Nat.pos_of_ne_zero (by simpa using hM)
    let mkFinM (i : Nat) : Fin nM := if h : i < nM then ⟨i, h⟩ else ⟨0, hmPos⟩
    let conceptsFn : Fin nC → ConceptDef nM := fun ci =>
      let (bM, nP) := conceptsRaw[ci.val]?.getD (-1, 0)
      let bound : Option (Fin nM) :=
        if bM >= 0 then some (mkFinM bM.toNat) else none
      { name := s!"c{ci.val}", measure := bound, params := List.replicate nP {} }
    let convEdges : List (ConvEdge nM Rat) :=
      convsRaw.toList.map fun (u, v, r, l) =>
        { u := mkFinM u, v := mkFinM v, rate := r, loss := l }
    let lex : Lexicon nM nC := {
      measureNames := fun mi => s!"m{mi.val}"
      converts := convEdges
      concepts := conceptsFn
    }
    match compileLexicon lex with
    | none => return s!"RES {caseId} ERR_LEX"
    | some clex =>
      if hV : nV == 0 then
        return s!"RES {caseId} ERR_GRAPH"
      else
        have hvPos : 0 < nV := Nat.pos_of_ne_zero (by simpa using hV)
        let mkFinV (i : Nat) : Fin nV := if h : i < nV then ⟨i, h⟩ else ⟨0, hvPos⟩
        let nodesFn : Fin nV → NodeDef nM nC := fun vi =>
          let (mIdx, cIdx, th, lk) := nodesRaw[vi.val]?.getD (0, -1, 0, 0)
          let cOpt : Option (Fin nC) :=
            if h : cIdx >= 0 ∧ cIdx.toNat < nC then some ⟨cIdx.toNat, h.2⟩ else none
          let ps := match cOpt with
            | some ci => List.replicate (conceptsFn ci).params.length 0
            | none    => []
          { measure := mkFinM mIdx, threshold := th, leak := lk, conceptId := cOpt, params := ps }
        let edgesList : List (EdgeDef nV) :=
          edgesRaw.toList.map fun (u, v, exI, w, bw) =>
            let exOpt : Option ExitKind :=
              if exI == 0 then some .flow
              else if exI == 1 then some .match_
              else if exI == 2 then some .rest
              else none
            { fromNode := mkFinV u, toNode := mkFinV v, exit := exOpt, weight := w, bandwidth := bw }
        let g : FlowGraph nM nC nV := { nodes := nodesFn, edges := edgesList }
        if !validateGraph clex g then
          return s!"RES {caseId} ERR_GRAPH"
        else
          let cg := lowerGraph clex g
          let adp := mkAdapter nM nC inRule outRules
          let mut vr := createRunCore cg ({} : TraceWorld) (0 : Nat) 0 1
          let mut wokenM : List Nat := []
          let mut wokenRecs : List (Nat × Char × Nat × Nat × Nat × Nat) := []
          let mut actEvBounds : List Nat := [0]
          let mut actIdx : Nat := 0
          for act in actions do
            match act with
            | .step dt =>
              vr := stepRunCore clex cg adp cfg vr dt
            | .wakeIn idx =>
              match vr.world.inHandles[idx]? with
              | some h =>
                if vr.run.status == .active && h.contextId == vr.run.contextId && h.runId == vr.run.runId then
                  match vr.run.inChannels.find? (fun c => c.channelId == h.slotId && !c.closed) with
                  | some ch =>
                    if !wokenM.contains ch.measureId.val then
                      wokenM := wokenM ++ [ch.measureId.val]
                    let sNode := surfaceNodeIdx nV ch.targetNode.val
                    let ord := (vr.world.chOrd.find? (fun p => p.1 == h.slotId)).map (·.2) |>.getD 0
                    if !(wokenRecs.any (fun r => r.2.2.2.2.1 == sNode)) then
                      wokenRecs := wokenRecs ++ [(actIdx, 'I', idx, ord, sNode, vr.world.trace.length)]
                  | none => pure ()
                vr := wakeChannelCore vr h
              | none   => pure ()
            | .wakeOut idx =>
              match vr.world.outHandles[idx]? with
              | some h =>
                if vr.run.status == .active && h.contextId == vr.run.contextId && h.runId == vr.run.runId then
                  match vr.run.outChannels.find? (fun c => c.channelId == h.slotId && !c.closed) with
                  | some ch =>
                    if !wokenM.contains ch.measureId.val then
                      wokenM := wokenM ++ [ch.measureId.val]
                    let sNode := surfaceNodeIdx nV ch.nodeId.val
                    let ord := (vr.world.chOrd.find? (fun p => p.1 == h.slotId)).map (·.2) |>.getD 0
                    if !(wokenRecs.any (fun r => r.2.2.2.2.1 == sNode)) then
                      wokenRecs := wokenRecs ++ [(actIdx, 'O', idx, ord, sNode, vr.world.trace.length)]
                  | none => pure ()
                vr := wakeChannelCore vr h
              | none   => pure ()
            | .cancel =>
              vr := cancelRunCore cg adp vr
            actEvBounds := actEvBounds ++ [vr.world.trace.length]
            actIdx := actIdx + 1
          let w := vr.world
          let mut mParts : List String := []
          for m in List.finRange nM do
            let L := vr.run.ledger m
            let h := physicalHeld cg vr.run m
            mParts := mParts ++ [s!"m{m.val}:{ratExactStr L.inflow},{ratExactStr L.convIn},{ratExactStr L.convOut},{ratExactStr L.absorbed},{ratExactStr L.unhandled},{ratExactStr h}"]
          let mStr := String.intercalate " " mParts
          let trStr := if w.trace.isEmpty then "-" else String.intercalate ";" w.trace
          let wokenStr := if wokenM.isEmpty then "-" else String.intercalate "," (wokenM.map toString)
          let wokenNodesStr :=
            if wokenRecs.isEmpty then "-"
            else String.intercalate "," (wokenRecs.map (fun (ai, d, ti, ord, vn, evIdx) => s!"{ai}:{d}:{ti}:{ord}:{vn}:{evIdx}"))
          let actEvStr := String.intercalate "," (actEvBounds.map toString)
          let slotToNode (slotId : Nat) : Int :=
            match vr.run.inChannels.find? (fun c => c.channelId == slotId) with
            | some ch => Int.ofNat (surfaceNodeIdx nV ch.targetNode.val)
            | none =>
              match vr.run.outChannels.find? (fun c => c.channelId == slotId) with
              | some ch => Int.ofNat (surfaceNodeIdx nV ch.nodeId.val)
              | none =>
                match vr.run.unhandledChs.find? (fun c => c.channelId == slotId) with
                | some ch => Int.ofNat (surfaceNodeIdx nV (unhandledKeyNode ch.key))
                | none =>
                  match vr.run.transientOrigins.find? (fun p => p.1 == slotId) with
                  | some p => Int.ofNat (surfaceNodeIdx nV p.2)
                  | none => -1
          let chNodeParts := w.chOrd.reverse.map (fun (slotId, ord) => s!"{ord}:{slotToNode slotId}")
          let chNodesStr := if chNodeParts.isEmpty then "-" else String.intercalate "," chNodeParts
          return s!"RES {caseId} OK status={statusNum vr.run.status} opens={w.openCount} steps={w.stepCount} closes={w.closeCount} diags={w.diagCount} d0={w.diag0} d1={w.diag1} d2={w.diag2} d3={w.diag3} d4={w.diag4} bsum={ratExactStr w.outBudgetSum} dtsum={ratExactStr w.dtSum} woken={wokenStr} wokennodes={wokenNodesStr} actev={actEvStr} chnodes={chNodesStr} trace={trStr} | {mStr}"

private def runCase (caseId : String) (lines : List String) : String :=
  match parseAndRunCase caseId lines with
  | .ok out  => out
  | .error e => s!"RES {caseId} ERR_PARSE {e}"

def runEvalStdin : IO Unit := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  let lines := content.splitOn "\n"
  let mut inCase := false
  let mut caseId := ""
  let mut buf : List String := []
  for raw in lines do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    if line.startsWith "CASE " then
      if inCase then
        IO.println s!"RES {caseId} ERR_PARSE missing_end"
      inCase := true
      caseId := (line.drop 5).trimAscii.toString
      buf := []
    else if line == "END" && inCase then
      IO.println (runCase caseId buf)
      inCase := false
      buf := []
    else if inCase then
      buf := buf ++ [line]
    else
      IO.println s!"RES _framing ERR_PARSE unexpected_line"
  if inCase then
    IO.println s!"RES {caseId} ERR_PARSE truncated_case"

end DiffOracle

def main (args : List String) : IO Unit := do
  if args.contains "--eval" then
    DiffOracle.runEvalStdin
    return
  IO.println s!"=== OGMR v{OGMR.Interface.Spec.formalVersionString} Lean 4 Verified Reference Oracle ==="
  let ex1Inf := Ex1.runDiscrete .infinite
  let ex1Big := Ex1.runDiscrete (.finite 1000000)
  assertTrue "Ex1 B=inf == B=1e6" (ex1Inf.world == ex1Big.world)
  assertTrue "Ex1 finished & exact values" (ex1Inf.run.status == .finished && ex1Inf.world.shockDmg == 56 && ex1Inf.world.heatDmg == 14 && ex1Inf.world.novaDmg == 3)
  let ex1Cont := Ex1.runContinuous
  assertTrue "Ex1 continuous single channels" (ex1Cont.world.sensorOpens == 1 && ex1Cont.world.shockOpens == 1 && ex1Cont.world.heatOpens == 1)
  let t1 := Ex1.runThrottled_1x1
  let t2 := Ex1.runThrottled_2x05
  let t4 := Ex1.runThrottled_4x025
  let tz := Ex1.runThrottled_withZeroTick
  assertTrue "Ex1 throttled substep+dt0 invariance" (t1.world == t2.world && t2.world == t4.world && t4.world == tz.world && t1.held Ex1.mMana == 6)
  assertTrue "Ex2A bare fireball" (Ex2.run2A.run.status == .finished && Ex2.run2A.world.propConsumed == 9 && Ex2.run2A.world.sparksTrail == 4 && Ex2.run2A.world.wallExplosion == 87)
  assertTrue "Ex2B pierce" (Ex2.run2B_pierce.run.status == .finished && Ex2.run2B_pierce.world.enemy1Dmg == 36 && Ex2.run2B_pierce.world.enemy2Dmg == 44)
  assertTrue "Ex2C self-loop pierce" (Ex2.run2C_selfLoop.run.status == .finished && Ex2.run2C_selfLoop.world.enemy1Dmg == 36 && Ex2.run2C_selfLoop.world.enemy2Dmg == 44)
  assertTrue "Ex2B max-range & partial" (Ex2.run2B_maxRange.world.selfDetDmg == 70 && Ex2.run2B_partial_mid.world.boomCount == 0 && Ex2.run2B_partial_end.world.selfDetDmg == 50)
  assertTrue "Ex3 escrow dormant & settlements" (Ex3.runFunded.world.escrowStepCalls == 0 && Ex3.runDeal.world.paidC == 100 && Ex3.runCancel.world.refundA == 60 && Ex3.runCancel.world.refundB == 40 && Ex3.runCrowdfundFail.world.refundA == 60)
  assertTrue "Ex4 laser keep-alive & exactSubstep" (Ex4.runEx4_t4.run.status == .active && Ex4.runEx4_t7.world.laserOpens == 1 && Ex4.runEx4_t7.world.laserEmitted == 30 && Ex4.runEx4_substep_t3.world.laserEmitted < Ex4.runEx4_fixed_t3.world.laserEmitted)
  assertTrue "Ex5 echo feedback & dead-state flush" (Ex5.runEx5.run.status == .finished && Ex5.runEx5.world.pulses == [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] && Ex5.runEx5.world.flushed == 5)
  assertTrue "Ex6 reversible shield" (Ex6.runEx6_naturalExpiry.world.upkeepPaid == 50 && Ex6.runEx6_shattered.world.bossRecoilDmg == 30 && Ex6.runEx6_shattered_dt1.world.bossRecoilDmg == 30 && Ex6.runEx6_cancelled.run.status == .cancelled && Ex6.runEx6_cancelled.world.bossRecoilDmg == 0)
  assertTrue "Ex7 anti-spam & coincidence" (Ex7.runSingleSourceSpam.world.summonCount == 0 && Ex7.runDualCoincidence.world.summonCount == 1 && Ex7.runStaggerWithinWindow.world.summonCount == 1 && Ex7.runStaggerOutsideWindow.world.summonCount == 0)
  IO.println "ALL VERIFIED SCENARIOS & ENGINE ORACLE ASSERTIONS PASSED!"
