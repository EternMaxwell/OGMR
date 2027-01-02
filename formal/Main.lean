import OGMR
import OGMR.Runtime.Examples

/-!
  # Main — Executable OGMR v1.0.0 Formally Verified Reference Oracle & Differential CLI

  Modes (mutually exclusive):
  - `ogmr_verify` (no args): executes all 7 verified `@[ogmr_example]` scenario assertions.
  - `ogmr_verify --eval`: strict batch differential oracle reading Lexicon/Graph/Adapter/Tick
    cases from stdin, rejecting malformed fixtures with `ERR_PARSE`, executing the verified
    Lean 4 `stepRunCore`/`cancelRunCore` Control-Volume engine, and printing exact rational
    per-measure ledgers plus full ordered per-event traces (including channel ordinal, dt,
    budget, topologyBandwidth, isolated `inLocus`/`outLocus` fibers, close reason,
    and interleaved diagnostics).
  - `ogmr_verify --version`: prints formal suite and specification version strings.
  - `ogmr_verify --protocol-version`: prints the differential oracle protocol identifier (`ogmr-oracle/1`).
  - `ogmr_verify --help` / `-h`: prints CLI usage and batch framing summary.
-/

open OGMR
open OGMR.Examples

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"ORACLE ASSERTION FAILED: {label}"

/-! ## Strict Batch Differential Oracle (`--eval`) -/

namespace DiffOracle

structure InRule where
  supply      : Rat := 0
  supplyMode  : Nat := 0   -- 0 = fixed, 1 = rate_x_dt, 2 = frac_budget
  bw          : Bandwidth Rat := .infinite
  closeOnOpen : Bool := false
  closeOnStep : Nat := 0
  openLoc     : Int := -1
  stepLoc     : Int := -1

structure OutRule where
  conceptIdx  : Int := -1
  bw          : Bandwidth Rat := .infinite
  closeOnOpen : Bool := false
  cons        : Rat := 0
  consMode    : Nat := 0   -- 0 = fixed, 1 = frac_budget
  closeOnStep : Nat := 0
  matchCount  : Nat := 0
  matchGain   : Rat := 0
  openLoc     : Int := -1
  stepLoc     : Int := -1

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
  chOrd        : List (ChannelId × Nat) := []
  nextOrd      : Nat := 0
  chSteps      : List (ChannelId × Nat) := []

private def closeReasonNum : CloseReason → Nat
  | .depleted  => 0
  | .byWorld   => 1
  | .cancelled => 2

private def flowKindChar : FlowKind → String
  | .continuous => "C"
  | .pulse      => "P"

private def diagCodeNum : DiagnosticCode → Nat
  | .bandwidthClamped   => 1
  | .suppliedClamped    => 2
  | .consumedClamped    => 3
  | .matchGainClamped   => 4
  | .activationLimitHit => 5
  | .unhandledLocus     => 6

private def ratExactStr (q : Rat) : String :=
  s!"{q.num}/{q.den}"

private def bwExactStr : Bandwidth Rat → String
  | .infinite => "INF"
  | .finite q => ratExactStr q

private def getOrAssignChOrd (w : TraceWorld) (cid : ChannelId) : TraceWorld × Nat :=
  match w.chOrd.find? (fun p => p.1 == cid) with
  | some p => (w, p.2)
  | none   =>
    let ord := w.nextOrd
    ({ w with chOrd := (cid, ord) :: w.chOrd, nextOrd := ord + 1 }, ord)

private def getChMap (xs : List (ChannelId × Nat)) (cid : ChannelId) : Nat :=
  match xs.find? (fun p => p.1 == cid) with
  | some p => p.2
  | none   => 0

private def incChStep (xs : List (ChannelId × Nat)) (cid : ChannelId) : List (ChannelId × Nat) :=
  let rec go : List (ChannelId × Nat) → List (ChannelId × Nat)
    | [] => [(cid, 1)]
    | (k, v) :: rest => if k == cid then (k, v + 1) :: rest else (k, v) :: go rest
  go xs

private def findOutRule (rules : List OutRule) (cIdx : Nat) : OutRule :=
  match rules.find? (fun r => r.conceptIdx == Int.ofNat cIdx) with
  | some r => r
  | none =>
    match rules.find? (fun r => r.conceptIdx < 0) with
    | some r => r
    | none   => {}

private def optLocOfInt (v : Int) : Option Nat :=
  if v >= 0 then some v.toNat else none

private def mkAdapter (nM nC : Nat) (inR : InRule) (outRs : List OutRule) :
    Adapter nM nC TraceWorld Nat where
  inChannelOpen := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let tb := bwExactStr info.topologyBandwidth
    let ev := s!"OI:{ord}:{info.measureId.val}:{tb}:{info.inLocus}"
    let w' := { w0 with openCount := w0.openCount + 1, trace := w0.trace ++ [ev] }
    (w', { bandwidth := inR.bw, newOutLocus := optLocOfInt inR.openLoc, shouldClose := inR.closeOnOpen })
  inChannelStep := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let stepNum := getChMap w0.chSteps info.channelId + 1
    let dtS := ratExactStr info.dTau
    let bS := bwExactStr info.budget
    let ev := s!"SI:{ord}:{info.measureId.val}:{dtS}:{bS}:{info.inLocus}:{info.outLocus}"
    let w' := { w0 with
      stepCount := w0.stepCount + 1
      dtSum := w0.dtSum + info.dTau
      trace := w0.trace ++ [ev]
      chSteps := incChStep w0.chSteps info.channelId }
    let amt :=
      if inR.supplyMode == 1 then inR.supply * info.dTau
      else if inR.supplyMode == 2 then
        match info.budget with
        | .infinite => inR.supply * info.dTau
        | .finite b => b * inR.supply
      else inR.supply
    let doClose := inR.closeOnStep > 0 && stepNum >= inR.closeOnStep
    (w', { supply := amt, newOutLocus := optLocOfInt inR.stepLoc, shouldClose := doClose })
  inChannelClose := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let rNum := closeReasonNum info.reason
    let ev := s!"CI:{ord}:{info.measureId.val}:{rNum}:{info.inLocus}:{info.outLocus}"
    { w0 with closeCount := w0.closeCount + 1, trace := w0.trace ++ [ev] }
  outChannelOpen := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let r := findOutRule outRs info.conceptId.val
    let tb := bwExactStr info.topologyBandwidth
    let fk := flowKindChar info.flowKind
    let ev := s!"OO:{ord}:{fk}:{info.measureId.val}:{info.conceptId.val}:{tb}:{info.inLocus}"
    let w' := { w0 with openCount := w0.openCount + 1, trace := w0.trace ++ [ev] }
    (w', { bandwidth := r.bw, newOutLocus := optLocOfInt r.openLoc, shouldClose := r.closeOnOpen })
  outChannelPulse := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let stepNum := getChMap w0.chSteps info.channelId + 1
    let bS := ratExactStr info.budget
    let ev := match info.conceptId with
      | some c => s!"SP:{ord}:O:{info.measureId.val}:{c.val}:{bS}:{info.inLocus}:{info.outLocus}"
      | none   => s!"SP:{ord}:U:{info.measureId.val}:-1:{bS}:{info.inLocus}:{info.outLocus}"
    let w' := { w0 with
      stepCount := w0.stepCount + 1
      outBudgetSum := w0.outBudgetSum + info.budget
      trace := w0.trace ++ [ev]
      chSteps := incChStep w0.chSteps info.channelId }
    match info.conceptId with
    | some c =>
      let r := findOutRule outRs c.val
      let cons := if r.consMode == 1 then info.budget * r.cons else r.cons
      let ms := (List.range r.matchCount).map fun k =>
        { hitLocus := stepNum * 100 + k + 1, gain := r.matchGain }
      (w', { consumed := cons, newOutLocus := optLocOfInt r.stepLoc,
             matchList := ms, shouldClose := false })
    | none => (w', {})
  outChannelStream := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let stepNum := getChMap w0.chSteps info.channelId + 1
    let dtS := ratExactStr info.dTau
    let bS := ratExactStr info.budget
    let ev := match info.conceptId with
      | some c => s!"SS:{ord}:O:{info.measureId.val}:{c.val}:{dtS}:{bS}:{info.inLocus}:{info.outLocus}"
      | none   => s!"SS:{ord}:U:{info.measureId.val}:-1:{dtS}:{bS}:{info.inLocus}:{info.outLocus}"
    let w' := { w0 with
      stepCount := w0.stepCount + 1
      outBudgetSum := w0.outBudgetSum + info.budget
      dtSum := w0.dtSum + info.dTau
      trace := w0.trace ++ [ev]
      chSteps := incChStep w0.chSteps info.channelId }
    match info.conceptId with
    | some c =>
      let r := findOutRule outRs c.val
      let cons := if r.consMode == 1 then info.budget * r.cons else r.cons
      let doClose := r.closeOnStep > 0 && stepNum >= r.closeOnStep
      let ms := (List.range r.matchCount).map fun k =>
        { hitLocus := stepNum * 100 + k + 1, gain := r.matchGain }
      (w', { consumed := cons, newOutLocus := optLocOfInt r.stepLoc,
             matchList := ms, shouldClose := doClose })
    | none => (w', {})
  outChannelClose := fun w info =>
    let (w0, ord) := getOrAssignChOrd w info.channelId
    let rNum := closeReasonNum info.reason
    let ev := s!"CO:{ord}:{info.measureId.val}:{info.conceptId.val}:{rNum}:{info.inLocus}:{info.outLocus}"
    { w0 with closeCount := w0.closeCount + 1, trace := w0.trace ++ [ev] }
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
    | .unhandledLocus     => w'
  cancelResidual := fun w info =>
    { w with trace := w.trace ++ [s!"CR:{info.measureId.val}:{ratExactStr info.amount}"] }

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

private def parseEdgeBwTokens : List String → Except String (Bandwidth Rat × List String)
  | "INF" :: rest => .ok (.infinite, rest)
  | numS :: denS :: rest => do
    let q ← parseRatStrict numS denS
    if q < 0 then
      .error s!"neg_bw:{numS}/{denS}"
    else
      .ok (normalizeAuthoringBandwidth (.finite q), rest)
  | _ => .error "missing_bw"

private def parseRawBwTokens : List String → Except String (Bandwidth Rat × List String)
  | "INF" :: rest => .ok (.infinite, rest)
  | numS :: denS :: rest => do
    let q ← parseRatStrict numS denS
    .ok (.finite q, rest)
  | _ => .error "missing_bw"

private def parseNatList (n : Nat) (toks : List String) : Except String (List Nat × List String) :=
  match n, toks with
  | 0, rest => .ok ([], rest)
  | k + 1, s :: rest => do
    let v ← parseNatStrict s
    let (vs, rem) ← parseNatList k rest
    .ok (v :: vs, rem)
  | _ + 1, [] => .error "missing_concept_measure"

private inductive Action where
  | step (dt : Rat)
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
  let mut conceptsRaw : Array (List Nat × Nat) := #[]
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
    | "CONCEPT" :: nAS :: rest =>
      let nAllowed ← parseNatStrict nAS
      let (allowedMs, rem) ← parseNatList nAllowed rest
      match rem with
      | [pS] =>
        let p ← parseNatStrict pS
        conceptsRaw := conceptsRaw.push (allowedMs, p)
      | _ => throw "bad_concept"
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
      let (bw, rem) ← parseEdgeBwTokens bwToks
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
    | "IN_RULE" :: sN :: sD :: smS :: rest =>
      let sup ← parseRatStrict sN sD
      let sm ← parseNatStrict smS
      if sm > 2 then throw s!"bad_supply_mode:{sm}"
      let (bw, rem) ← parseRawBwTokens rest
      match rem with
      | [coS, clS, olS, slS] =>
        let co ← parseNatStrict coS
        if co > 1 then throw s!"bad_close_on_open:{co}"
        let cl ← parseNatStrict clS
        let ol ← parseIntStrict olS
        if ol < -1 then throw s!"bad_open_loc:{ol}"
        let sl ← parseIntStrict slS
        if sl < -1 then throw s!"bad_step_loc:{sl}"
        inRule := { supply := sup, supplyMode := sm, bw := bw, closeOnOpen := (co == 1),
                    closeOnStep := cl, openLoc := ol, stepLoc := sl }
      | _ => throw s!"bad_in_rule:{raw}"
    | "OUT_RULE" :: cS :: rest =>
      let cIdx ← parseIntStrict cS
      if cIdx < -1 then throw s!"bad_out_rule_concept:{cIdx}"
      let (bw, rem) ← parseRawBwTokens rest
      match rem with
      | [coS, cN, cD, cmS, csS, mcS, mgN, mgD, olS, slS] =>
        let co ← parseNatStrict coS
        if co > 1 then throw s!"bad_close_on_open:{co}"
        let k ← parseRatStrict cN cD
        let cm ← parseNatStrict cmS
        if cm > 1 then throw s!"bad_consumed_mode:{cm}"
        let cs ← parseNatStrict csS
        let mc ← parseNatStrict mcS
        let mg ← parseRatStrict mgN mgD
        let ol ← parseIntStrict olS
        if ol < -1 then throw s!"bad_open_loc:{ol}"
        let sl ← parseIntStrict slS
        if sl < -1 then throw s!"bad_step_loc:{sl}"
        outRules := outRules ++ [{
          conceptIdx := cIdx, bw := bw, closeOnOpen := (co == 1), cons := k, consMode := cm,
          closeOnStep := cs, matchCount := mc, matchGain := mg, openLoc := ol, stepLoc := sl
        }]
      | _ => throw s!"bad_out_rule:{raw}"
    | ["STEP", dtN, dtD] =>
      let dt ← parseRatStrict dtN dtD
      if dt < 0 then throw "neg_dt"
      actions := actions ++ [.step dt]
    | ["CANCEL"] =>
      actions := actions ++ [.cancel]
    | _ => throw s!"unknown_line:{raw}"

  if !sawLex then throw "missing_lex"
  if conceptsRaw.size != nC then throw s!"concept_count_mismatch:{conceptsRaw.size}!={nC}"
  if sawGraph && nodesRaw.size != nV then throw s!"node_count_mismatch:{nodesRaw.size}!={nV}"

  for (allowedMs, _) in conceptsRaw do
    for m in allowedMs do
      if m >= nM then throw s!"concept_measure_oob:{m}"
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
        let (_, nP) := conceptsRaw[ci.val]?.getD ([], 0)
        { name := s!"c{ci.val}", allowedMeasures := [], params := List.replicate nP {} }
    }
    match compileLexicon lex0 with
    | none => return s!"RES {caseId} ERR_LEX"
    | some _ =>
      if !sawGraph then
        return s!"RES {caseId} OK status=0 opens=0 steps=0 closes=0 diags=0 d0=0 d1=0 d2=0 d3=0 d4=0 asums=0/1 dtsum=0/1 trace=- | "
      else return s!"RES {caseId} ERR_GRAPH"
  else
    have hmPos : 0 < nM := Nat.pos_of_ne_zero (by simpa using hM)
    let mkFinM (i : Nat) : Fin nM := if h : i < nM then ⟨i, h⟩ else ⟨0, hmPos⟩
    let conceptsFn : Fin nC → ConceptDef nM := fun ci =>
      let (allowedMs, nP) := conceptsRaw[ci.val]?.getD ([], 0)
      { name := s!"c{ci.val}", allowedMeasures := allowedMs.map mkFinM, params := List.replicate nP {} }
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
        match snapFlowGraphExitWeights g with
        | .error _ => return s!"RES {caseId} ERR_GRAPH"
        | .ok g' =>
          if !validateGraph clex g' then
            return s!"RES {caseId} ERR_GRAPH"
          else
            let cg := lowerGraph clex g'
            let adp := mkAdapter nM nC inRule outRules
            let mut vr := createRunCore cg ({} : TraceWorld) (0 : Nat) 0 1
            for act in actions do
              match act with
              | .step dt =>
                vr := stepRunCore clex cg adp cfg vr dt
              | .cancel =>
                vr := cancelRunCore cg adp vr
            let w := vr.world
            let mut mParts : List String := []
            for m in List.finRange nM do
              let L := vr.run.ledger m
              let h := physicalHeld cg vr.run m
              mParts := mParts ++ [s!"m{m.val}:{ratExactStr L.inflow},{ratExactStr L.convIn},{ratExactStr L.convOut},{ratExactStr L.absorbed},{ratExactStr L.unhandled},{ratExactStr h},{ratExactStr L.cancelled}"]
            let mStr := String.intercalate " " mParts
            let trStr := if w.trace.isEmpty then "-" else String.intercalate ";" w.trace
            return s!"RES {caseId} OK status={statusNum vr.run.status} opens={w.openCount} steps={w.stepCount} closes={w.closeCount} diags={w.diagCount} d0={w.diag0} d1={w.diag1} d2={w.diag2} d3={w.diag3} d4={w.diag4} asums={ratExactStr w.outBudgetSum} dtsum={ratExactStr w.dtSum} trace={trStr} | {mStr}"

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

private def printUsage : IO Unit := do
  IO.println "Usage: ogmr_verify [OPTION]"
  IO.println ""
  IO.println "Modes (mutually exclusive):"
  IO.println "  (no arguments)      Run all 7 verified @[ogmr_example] scenario assertions."
  IO.println "  --eval              Run batch differential oracle reading cases from stdin to EOF."
  IO.println "  --version           Print formal suite and specification versions."
  IO.println "  --protocol-version  Print differential oracle framing protocol version (ogmr-oracle/1)."
  IO.println "  -h, --help          Show this help message and exit."
  IO.println ""
  IO.println "Batch framing (--eval, protocol ogmr-oracle/1):"
  IO.println "  Input:  CASE <id> ... END blocks on stdin (LEX, CONCEPT, CONV, GRAPH, NODE, EDGE, CFG, IN_RULE, OUT_RULE, STEP, CANCEL)."
  IO.println "  Output: RES <id> OK status=... opens=... steps=... closes=... diags=... d0=... d1=... d2=... d3=... d4=... asums=... dtsum=... trace=... | m0:..."
  IO.println "          RES <id> ERR_LEX | ERR_GRAPH | ERR_PARSE <reason>"

private def runVerifiedScenarios : IO Unit := do
  IO.println s!"=== OGMR v{OGMR.Interface.Spec.formalVersionString} Lean 4 Verified Reference Oracle ==="
  let ex1Full := Ex1.runDiscrete none
  let ex1Cap  := Ex1.runDiscrete (some 1000000)
  assertTrue "Ex1 full == cap 1e6" (ex1Full.world == ex1Cap.world)
  assertTrue "Ex1 finished & exact values" (ex1Full.run.status == .finished && ex1Full.world.shockDmg == 56 && ex1Full.world.heatDmg == 14 && ex1Full.world.novaDmg == 3)
  let ex1Cont := Ex1.runContinuous
  assertTrue "Ex1 continuous single channels" (ex1Cont.world.sensorOpens == 1 && ex1Cont.world.shockOpens == 1 && ex1Cont.world.heatOpens == 1)
  let t1 := Ex1.runThrottled_1x1
  let t2 := Ex1.runThrottled_2x05
  let t4 := Ex1.runThrottled_4x025
  let tz := Ex1.runThrottled_withZeroTick
  assertTrue "Ex1 throttled substep+dt0 invariance" (t1.world == t2.world && t2.world == t4.world && t4.world == tz.world && t1.held Ex1.mMana == 6)
  assertTrue "Ex2A bare fireball" (Ex2.run2A.run.status == .finished && Ex2.run2A.world.lastCloseDist == 30 && Ex2.run2A.world.propConsumed == 9 && Ex2.run2A.world.sparksTrail == 4 && Ex2.run2A.world.wallExplosion == 87)
  assertTrue "Ex2B pierce" (Ex2.run2B_pierce.run.status == .finished && Ex2.run2B_pierce.world.lastCloseDist == 40 && Ex2.run2B_pierce.world.enemy1Dmg == 36 && Ex2.run2B_pierce.world.enemy2Dmg == 44)
  assertTrue "Ex2C self-loop pierce" (Ex2.run2C_selfLoop.run.status == .finished && Ex2.run2C_selfLoop.world.enemy1Dmg == 36 && Ex2.run2C_selfLoop.world.enemy2Dmg == 44)
  assertTrue "Ex2B max-range & partial" (Ex2.run2B_maxRange.world.selfDetDmg == 70 && Ex2.run2B_partial_mid.world.boomCount == 0 && Ex2.run2B_partial_end.world.selfDetDmg == 50)
  assertTrue "Ex3 escrow held & settlements" (Ex3.runFunded.run.status == .active && Ex3.runFunded.held Ex3.mGold == 100 && Ex3.runFunded.world.paidC == 0 && Ex3.runDeal.world.paidC == 100 && Ex3.runCancel.world.refundA == 60 && Ex3.runCancel.world.refundB == 40 && Ex3.runCrowdfundFail.world.refundA == 60)
  assertTrue "Ex4 laser keep-alive & exactSubstep" (Ex4.runEx4_t4.run.status == .active && Ex4.runEx4_t7.world.laserOpens == 1 && Ex4.runEx4_t7.world.laserEmitted == 30 && Ex4.runEx4_substep_t3.world.laserEmitted < Ex4.runEx4_fixed_t3.world.laserEmitted)
  assertTrue "Ex5 echo feedback & dead-state flush" (Ex5.runEx5.run.status == .finished && Ex5.runEx5.world.pulses == [50, 5, 5, 5, 5, 5, 5, 5, 5, 5] && Ex5.runEx5.world.flushed == 5)
  assertTrue "Ex6 reversible shield" (Ex6.runEx6_naturalExpiry.world.upkeepPaid == 50 && Ex6.runEx6_shattered.world.bossRecoilDmg == 30 && Ex6.runEx6_shattered_dt1.world.bossRecoilDmg == 30 && Ex6.runEx6_cancelled.run.status == .cancelled && Ex6.runEx6_cancelled.world.bossRecoilDmg == 0)
  assertTrue "Ex7 anti-spam & coincidence" (Ex7.runSingleSourceSpam.world.summonCount == 0 && Ex7.runDualCoincidence.world.summonCount == 1 && Ex7.runStaggerWithinWindow.world.summonCount == 1 && Ex7.runStaggerOutsideWindow.world.summonCount == 0)
  assertTrue "ExBwCycle contractive finite-BW compliance" (ExBwCycle.runTick1.run.status == .active && ExBwCycle.runTick1.world.aConsumed == 1 && ExBwCycle.runTick1.world.aSteps == 1 && ExBwCycle.runTick1.held ExBwCycle.mMana == (1 : Rat) / 2 && ExBwCycle.runTick2.run.status == .finished && ExBwCycle.runTick2.world.aConsumed == (3 : Rat) / 2 && ExBwCycle.runTick2.world.unhandledTotal == (1 : Rat) / 2 && ExBwCycle.runTick2.held ExBwCycle.mMana == 0)
  IO.println "ALL VERIFIED SCENARIOS & ENGINE ORACLE ASSERTIONS PASSED!"

def main (args : List String) : IO Unit := do
  match args with
  | [] => runVerifiedScenarios
  | ["--eval"] => DiffOracle.runEvalStdin
  | ["--version"] =>
    IO.println s!"ogmr_verify v{OGMR.Interface.Spec.formalVersionString} (Spec v{OGMR.Interface.Spec.specVersionString})"
  | ["--protocol-version"] =>
    IO.println "ogmr-oracle/1"
  | ["--help"] | ["-h"] =>
    printUsage
  | [unknown] =>
    IO.eprintln s!"ogmr_verify: unknown option '{unknown}' (run 'ogmr_verify --help' for usage)"
    IO.Process.exit 1
  | _ =>
    let joined := String.intercalate " " args
    IO.eprintln s!"ogmr_verify: invalid arguments '{joined}' (modes are mutually exclusive; run 'ogmr_verify --help' for usage)"
    IO.Process.exit 1
