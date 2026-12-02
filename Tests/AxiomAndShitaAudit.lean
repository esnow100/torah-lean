import Lean
import HalachaLib

/-!
# `Tests.AxiomAndShitaAudit` — Automatic Full-Environment Axiom Audit & Multi-Siman CLI

1. **Automatic Compile-Time Axiom Audit** (`Lean.collectAxioms` over the entire `Environment`):
   Scans EVERY theorem and definition in the `HalachaLib` namespace automatically—no
   manual allowlist that can go stale! Fails compilation if ANY declaration depends on
   `sorryAx`, `Lean.trustCompiler`, or any non-standard custom axiom.
2. **Uniform Dispute-Driven CLI (`main`)**:
   Demonstrates Siman 87 (*Basar B'Chalav* + *BasicKashrus*), *Chanan* (YD 92:1–4),
   Multi-Ingredient *Ta'aruvos* (YD 98–101), and *Nat bar Nat* + *Davar Charif*
   (YD 95–96, 103) through one uniform `HalachicResolution` renderer.
-/

open Lean
open HalachaLib
open HalachaLib.Issurim
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Taaruvos
open HalachaLib.YorehDeah.NatBarNat

def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def isProjectDecl (nm : Name) : Bool :=
  let userNm := (privateToUserName? nm).getD nm
  (userNm.getRoot == `HalachaLib || userNm.getRoot == `Tests) &&
    !userNm.isInternal && !userNm.isInternalDetail

/-- **Trace-Guided Scalability & Short-Circuiting Verification:**
1. Settled scenarios across Siman 87, 92, and 95 incur **0 branches** (`branchCount = 0`).
2. Composing all 3 Simanim (8 total dispute axes) where 2 axes are active produces
   only those 2 active disputes (3 minimal path-sensitive positions instead of 4).
3. Composing a *D'Oraisa* prohibition with 3 downstream contested modules collapses
   stepwise to `branchCount = 0` (*L'Kuli Alma* `ASSUR (D'Oraisa)`) and retains ONLY
   the 2 unanimous `BasicKashrus` citation receipts (zero leaked one-sided citations). -/
theorem Tests.disputeTree_scalability_and_short_circuit_audit :
    let porkInMilk : FoodMixture :=
      ⟨⟨.behemahTemeah, .flesh⟩, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let beefInMaleMilk : FoodMixture :=
      ⟨⟨.behemahTehorah .shor, .flesh⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
    let chananSplit : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000, stirredOrCovered := false }
    let cleanDairy : Utensil := ⟨.dairy, true, false⟩
    let compoundTwo : DisputeTree PsakResult :=
      combineVerdictTrees
        [ evalBasarBeChalavVerdictTree
            ⟨⟨.ofTahor, .flesh⟩, .pareveSubstitute, true, .lchatchila⟩ (.eat (.cooked .fire)),
          evalChananRestOfPotTree chananSplit,
          evalEatCookedPareveWithTree cleanDairy false .meat .lchatchila ]
    let compoundShortCircuit : DisputeTree PsakResult :=
      combineVerdictTrees
        ( (evalBasicKashrus porkInMilk (.eat (.cooked .fire))).map DisputeTree.leaf ++
          [ evalBasarBeChalavVerdictTree beefInMaleMilk (.eat (.cooked .fire)),
            evalChananRestOfPotTree chananSplit,
            evalEatCookedPareveWithTree cleanDairy false .meat .lchatchila ] )
    (evalFullPsakTree porkInMilk (.eat (.cooked .fire))).branchCount = 0 ∧
    (evalChananRestOfPotTree { chananSplit with stirredOrCovered := true }).branchCount = 0 ∧
    (evalEatCookedPareveWithTree ⟨.nonKosherIssur .maachalosAsuros, true, false⟩ false .pareve .bdieved).branchCount = 0 ∧
    compoundTwo.toResolution.activeDisputes = [disputeChananOnOtherIssurim, disputeNatBarNatLchatchila] ∧
    compoundTwo.toResolution.positions.length = 3 ∧
    compoundShortCircuit.branchCount = 0 ∧
    compoundShortCircuit.toResolution.isKuliAlma = true ∧
    (compoundShortCircuit.toResolution.positions.map (fun p => p.result.receipts.length)) = [2] := by
  decide

#eval show MetaM Unit from do
  let env ← getEnv
  let mut thmCount : Nat := 0
  let mut defCount : Nat := 0
  let checkDecl (nm : Name) (cinfo : ConstantInfo) (counts : Nat × Nat) : MetaM (Nat × Nat) := do
    if !isProjectDecl nm then
      return counts
    match cinfo with
    | .thmInfo _ =>
      let axioms ← collectAxioms nm
      for ax in axioms do
        if !(ax ∈ allowedAxioms) then
          throwError "AUDIT FAILED: theorem {nm} depends on disallowed axiom {ax}"
      return (counts.1 + 1, counts.2)
    | .defnInfo _ =>
      let axioms ← collectAxioms nm
      for ax in axioms do
        if !(ax ∈ allowedAxioms) then
          throwError "AUDIT FAILED: definition {nm} depends on disallowed axiom {ax}"
      return (counts.1, counts.2 + 1)
    | .axiomInfo _ =>
      throwError "AUDIT FAILED: custom axiom declaration found in project: {nm}"
    | _ =>
      return counts
  for (nm, cinfo) in env.constants.map₁.toList do
    (thmCount, defCount) ← checkDecl nm cinfo (thmCount, defCount)
  for (nm, cinfo) in env.constants.map₂.toList do
    (thmCount, defCount) ← checkDecl nm cinfo (thmCount, defCount)
  if thmCount < 60 then
    throwError "AUDIT SANITY CHECK FAILED: expected at least 60 project theorems, found {thmCount}"
  IO.println s!"AXIOM AUDIT PASSED: {thmCount} theorems and {defCount} definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms)."

private def renderReceipts (indent : String) (res : PsakResult) : String :=
  let lines := res.receipts.map (fun c => s!"{indent}- {c.source}: {c.principle}")
  String.intercalate "\n" lines

private def renderResolution (title : String) (res : HalachicResolution) : String :=
  let disputes := res.activeDisputes
  let disputeSummary :=
    if disputes.isEmpty then "None (L'Kuli Alma)"
    else String.intercalate "; " (disputes.map (fun d => s!"{d.title} [{d.source}]"))
  let posBlocks := res.positions.map fun pos =>
    let header :=
      if pos.assumptions.isEmpty then
        s!"  * [Unconditional — L'Kuli Alma] -> {pos.result.ruling.pretty}"
      else
        let assumps := String.intercalate " AND " (pos.assumptions.map fun c =>
          s!"{String.intercalate ", " c.anchors} ({c.label})")
        s!"  * [{assumps}] -> {pos.result.ruling.pretty}"
    let boundStr :=
      if pos.result.posekBoundaries.isEmpty then ""
      else
        let qs := pos.result.posekBoundaries.map (fun b =>
          s!"      [POSEK BOUNDARY] ({b.citation.source}): {b.question}")
        "\n" ++ String.intercalate "\n" qs
    header ++ boundStr ++ "\n" ++ renderReceipts "      " pos.result
  s!"=== {title} ===\n  Active Disputes: {disputeSummary}\n{String.intercalate "\n" posBlocks}\n"

def main : IO Unit := do
  -- Siman 87 (Basar B'Chalav + BasicKashrus multi-issur composition)
  let porkInMilk : FoodMixture :=
    ⟨⟨.behemahTemeah, .flesh⟩, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
  let beefInMaleMilk : FoodMixture :=
    ⟨⟨.behemahTehorah .shor, .flesh⟩, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
  let beefInRawWhey : FoodMixture :=
    ⟨⟨.behemahTehorah .shor, .flesh⟩, .rawWheyNesiuvai, false, .bdieved⟩

  -- 1. Chanan b'She'ar Issurim inside exact Mechaber vs. Rema divergence window (YD 92:4)
  -- Drop = 2mL non-kosher fat on 50mL chicken piece (< 120mL!), rest of pot = 1000mL
  -- Notice: 60 * 2 = 120 <= 1000 < 60 * (50 + 2) = 3120!
  let chananSplit : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000, stirredOrCovered := false }

  -- 2. Same scenario, EXCEPT pot was stirred/covered -> saves entire pot L'Kuli Alma!
  let chananStirred : ChananDropScenario :=
    { chananSplit with stirredOrCovered := true }

  -- 3. Same scenario under Hefsed Merubah -> Rema side surfaces PosekBoundary!
  let chananHefsed : ChananDropScenario :=
    { chananSplit with hefsedMerubah := true }

  -- 4. Multi-ingredient soup pot with a whole insect (Beryah, 1mL in 5000mL soup)
  let soupWithBeryah : CookedPot :=
    { ingredients := [
        ⟨"chicken broth", .permitted, 4000, false, false, false⟩,
        ⟨"vegetables",    .permitted, 1000, false, false, false⟩,
        ⟨"whole insect",  .forbidden .maachalosAsuros .doraisa, 1, true, false, false⟩
      ] }

  -- 5. Nat bar Nat d'Heteira L'Chatchila: clean Ben Yomo dairy pot -> pareve pasta -> eaten with meat
  let cleanBenYomoDairyPot : Utensil := ⟨.dairy, true, false⟩
  let cleanEinoBenYomoDairyPot : Utensil := ⟨.dairy, false, false⟩
  let cleanBenYomoTreifPot : Utensil := ⟨.nonKosherIssur .maachalosAsuros, true, false⟩

  -- 6. Multi-Siman compound composition via `combineVerdictTrees` (8 total axes across YD 87, 92, 95–96!)
  let compoundTwoDisputes : DisputeTree PsakResult :=
    combineVerdictTrees
      [ evalBasarBeChalavVerdictTree
          ⟨⟨.ofTahor, .flesh⟩, .pareveSubstitute, true, .lchatchila⟩ (.eat (.cooked .fire)),
        evalChananRestOfPotTree chananSplit,
        evalEatCookedPareveWithTree cleanBenYomoDairyPot false .meat .lchatchila ]

  let compoundDoraisaShortCircuit : DisputeTree PsakResult :=
    combineVerdictTrees
      ( (evalBasicKashrus porkInMilk (.eat (.cooked .fire))).map DisputeTree.leaf ++
        [ evalBasarBeChalavVerdictTree beefInMaleMilk (.eat (.cooked .fire)),
          evalChananRestOfPotTree chananSplit,
          evalEatCookedPareveWithTree cleanBenYomoDairyPot false .meat .lchatchila ] )

  IO.println (renderResolution "S1. Pork cooked in kosher cow milk — EATING (YD 79 + 87:3 safety guarantee)"
    (evalResolution porkInMilk (.eat (.cooked .fire))))
  IO.println (renderResolution "S2. Pork cooked in kosher cow milk — HANA'AH (YD 87:3)"
    (evalResolution porkInMilk (.benefit (.cooked .fire))))
  IO.println (renderResolution "S3. Beef cooked in male animal milk (Chalav Zachar, YD 87:6)"
    (evalResolution beefInMaleMilk (.eat (.cooked .fire))))
  IO.println (renderResolution "S4. Beef cooked in raw cheese whey (Nesiuvai, YD 87:8 D'Oraisa vs D'Rabbanan split)"
    (evalResolution beefInRawWhey (.eat (.cooked .fire))))
  IO.println (renderResolution "A1. Non-kosher fat drop (2mL) on 50mL piece in 1000mL unstirred pot (YD 92:4)"
    (evalChananResolution chananSplit))
  IO.println (renderResolution "A2. Same drop, but pot was stirred/covered (YD 92:1–2)"
    (evalChananResolution chananStirred))
  IO.println (renderResolution "A3. Same unstirred drop with Hefsed Merubah (YD 92:4 Posek Boundary)"
    (evalChananResolution chananHefsed))
  IO.println (renderResolution "A4. 5000mL soup pot containing 1mL whole insect (Beryah, YD 100:1)"
    ⟨[⟨[], combineVerdicts [evalCookedPotBitul soupWithBeryah]⟩]⟩)
  IO.println (renderResolution "A5. Pareve pasta in clean Ben Yomo dairy pot, eaten with meat L'Chatchila (YD 95:2)"
    (evalNatBarNatResolution cleanBenYomoDairyPot false .meat .lchatchila))
  IO.println (renderResolution "A6. Onions (Charif) in clean Ben Yomo dairy pot, eaten cold with meat B'Dieved (YD 95:2 / 96:4)"
    (evalNatBarNatResolution cleanBenYomoDairyPot true .meat .bdieved false))
  IO.println (renderResolution "A7. Onions (Charif) in clean Eino Ben Yomo dairy pot, eaten with meat (YD 96 / 103:6)"
    (evalNatBarNatResolution cleanEinoBenYomoDairyPot true .meat .bdieved))
  IO.println (renderResolution "A8. Pareve pasta in clean Ben Yomo Treif pot (Nat bar Nat d'Issura, YD 95:1)"
    (evalNatBarNatResolution cleanBenYomoTreifPot false .pareve .bdieved))
  IO.println (renderResolution "C1. Multi-Siman DisputeTree (YD 87 + 92 + 95): isolates ONLY 2 active disputes out of 8 total"
    compoundTwoDisputes.toResolution)
  IO.println (renderResolution "C2. Multi-Siman D'Oraisa Short-Circuit (YD 79 + 87:6 + 92:4 + 95:2): collapses 3 disputes to L'Kuli Alma"
    compoundDoraisaShortCircuit.toResolution)
