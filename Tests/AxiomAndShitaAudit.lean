import Lean
import HalachaLib

/-!
# `Tests.AxiomAndShitaAudit` — Automatic Full-Environment Axiom Audit & Multi-Siman CLI

1. **Automatic Compile-Time Axiom Audit** (`Lean.collectAxioms` over the entire `Environment`):
   Scans EVERY theorem and definition in the `HalachaLib` and `Tests` namespaces automatically—
   no manual allowlist that can go stale! Fails compilation if ANY declaration depends on
   `sorryAx`, `Lean.trustCompiler`, or any non-standard custom axiom.
2. **Canonical *Posek* Profiles (`canonicalProfiles`)**:
   Maps each multi-axis `HalachicPosition` to recognized *Poskim* (`Mechaber / Sefard`,
   `Rema / Ashkenaz`, `Shach / Ashkenaz`, `Rambam / Yesh Machmirin`) and flags synthetic
   cross-shita combinations that no standard *Posek* holds simultaneously (e.g., Mechaber on
   YD 92:4 + Rema on YD 95:2).
3. **Uniform Dispute-Driven CLI (`main`)**:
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

/-! ## Canonical *Posek* Profiles Across All 8 Dispute Axes (YD 87, 92, 95–96, 103) -/

def profileMechaberSefard : HalachicProfile :=
  { name := "Mechaber / Sefard"
    valuation := fun id =>
      if id == disputeChananOnOtherIssurim.id then false
      else if id == disputeNatBarNatLchatchila.id then true
      else if id == disputeCharifEinoBenYomo.id then true
      else ShitaMechaber.bundle.toValuation id }

def profileRemaAshkenaz : HalachicProfile :=
  { name := "Rema / Ashkenaz"
    valuation := fun id =>
      if id == disputeChananOnOtherIssurim.id then true
      else if id == disputeNatBarNatLchatchila.id then false
      else if id == disputeCharifEinoBenYomo.id then true
      else ShitaRema.bundle.toValuation id }

def profileShachAshkenaz : HalachicProfile :=
  { name := "Shach / Ashkenaz"
    valuation := fun id =>
      if id == disputeChananOnOtherIssurim.id then true
      else if id == disputeNatBarNatLchatchila.id then false
      else if id == disputeCharifEinoBenYomo.id then true
      else ShitaShach.bundle.toValuation id }

def profileRambamRif : HalachicProfile :=
  { name := "Rambam / Rif"
    valuation := fun id =>
      if id == disputeChananOnOtherIssurim.id then false
      else if id == disputeNatBarNatLchatchila.id then true
      else if id == disputeCharifEinoBenYomo.id then false
      else ShitaRambamRif.bundle.toValuation id }

def canonicalProfiles : List HalachicProfile :=
  [profileMechaberSefard, profileRemaAshkenaz, profileShachAshkenaz, profileRambamRif]

/-- **Trace-Guided Scalability, Short-Circuiting & Canonical Profile Audit:**
1. Settled scenarios across Siman 87, 92, and 95 incur **0 branches** (`branchCount = 0`).
2. Composing all 3 Simanim (8 total dispute axes) where 2 axes are active produces
   only those 2 active disputes (3 minimal path-sensitive positions in full sensitivity mode,
   filtering cleanly down to **2** canonical Posek positions — excluding the synthetic
   Mechaber-92:4 + Rema-95:2 hybrid!).
3. Composing a *D'Oraisa* prohibition with 3 downstream contested modules collapses
   stepwise to `branchCount = 0` (*L'Kuli Alma* `ASSUR (D'Oraisa)`) and retains ONLY
   the 2 unanimous `BasicKashrus` citation receipts (zero leaked one-sided citations).
4. Every position in every resolution carries non-empty citation receipts. -/
theorem Tests.disputeTree_scalability_and_short_circuit_audit :
    let porkInMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let beefInMaleMilk : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
    let chananSplit : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
        stirring := .stirredLaterOnly }
    let cleanDairy : Utensil := ⟨.dairy, true, false⟩
    let compoundTwo : DisputeTree PsakResult :=
      combineVerdictTrees
        [ evalBasarBeChalavVerdictTree
            ⟨.ofTahor .flesh, .pareveSubstitute, true, .lchatchila⟩ (.eat (.cooked .fire)),
          evalChananRestOfPotTree chananSplit,
          evalEatCookedPareveWithTree cleanDairy false .meat (.eatAlreadyCookedFood .lchatchila) ]
    let compoundShortCircuit : DisputeTree PsakResult :=
      combineVerdictTrees
        ( (evalBasicKashrus porkInMilk (.eat (.cooked .fire))).map DisputeTree.leaf ++
          [ evalBasarBeChalavVerdictTree beefInMaleMilk (.eat (.cooked .fire)),
            evalChananRestOfPotTree chananSplit,
            evalEatCookedPareveWithTree cleanDairy false .meat (.eatAlreadyCookedFood .lchatchila) ] )
    (evalFullPsakTree porkInMilk (.eat (.cooked .fire))).branchCount = 0 ∧
    (evalChananRestOfPotTree { chananSplit with stirring := .stirredOrCoveredInitially }).branchCount = 0 ∧
    (evalEatCookedPareveWithTree ⟨.nonKosherIssur .maachalosAsuros, true, false⟩ false .pareve
      (.eatAlreadyCookedFood .bdieved)).branchCount = 0 ∧
    compoundTwo.toResolution.activeDisputes = [disputeChananOnOtherIssurim, disputeNatBarNatLchatchila] ∧
    compoundTwo.toResolution.positions.length = 3 ∧
    compoundTwo.toResolution.positions.all (fun p => !p.result.receipts.isEmpty) = true ∧
    compoundShortCircuit.branchCount = 0 ∧
    compoundShortCircuit.toResolution.isKuliAlma = true ∧
    (compoundShortCircuit.toResolution.positions.map (fun p => p.result.receipts.length)) = [2] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  rw [List.all_eq_true]
  intro p hp
  have hne := combineVerdictTrees_nonempty_receipts _ (by simp) p hp
  cases h : p.result.receipts with
  | nil => exact absurd h hne
  | cons _ _ => rfl

/-- **Canonical Posek Profile Filtering (Audit #13):**
On the 2-dispute compound scenario (`YD 92:4` + `YD 95:2`), full axis sensitivity lists
3 positions (including the synthetic Mechaber-92:4 + Rema-95:2 hybrid), while
`canonicalPositions canonicalProfiles` filters cleanly down to the 2 genuine *Posek* positions! -/
theorem Tests.canonical_profiles_filter_synthetic_hybrid :
    let chananSplit : ChananDropScenario :=
      { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
        stirring := .stirredLaterOnly }
    let cleanDairy : Utensil := ⟨.dairy, true, false⟩
    let res := (combineVerdictTrees
      [ evalChananRestOfPotTree chananSplit,
        evalEatCookedPareveWithTree cleanDairy false .meat (.eatAlreadyCookedFood .lchatchila) ]).toResolution
    res.positions.length = 3 ∧
    (res.canonicalPositions canonicalProfiles).length = 2 := by
  refine ⟨by decide, by decide⟩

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
  if thmCount < 100 then
    throwError "AUDIT SANITY CHECK FAILED: expected at least 100 kernel theorem declarations, found {thmCount}"
  IO.println s!"AXIOM AUDIT PASSED: {thmCount} kernel theorem declarations (hand-written + Lean-generated) and {defCount} definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms)."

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
        let matched := pos.matchingProfiles canonicalProfiles
        let profTag :=
          if matched.isEmpty then
            " [Synthetic axis combination — no standard Posek holds all assumptions]"
          else
            s!" [Profiles: {String.intercalate ", " matched}]"
        s!"  * [{assumps}]{profTag} -> {pos.result.ruling.pretty}"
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
    ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
  let beefInMaleMilk : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩
  let beefInRawWhey : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .rawWheyNesiuvai, false, .bdieved⟩

  -- 1. Chanan b'She'ar Issurim inside exact Mechaber vs. Rema divergence window (YD 92:4)
  -- Drop = 2mL non-kosher fat on 50mL chicken piece (< 120mL!), rest of pot = 1000mL
  -- Notice: 60 * 2 = 120 <= 1000 < 60 * (50 + 2) = 3120!
  let chananSplit : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000,
      stirring := .stirredLaterOnly }

  -- 2. Same scenario, EXCEPT pot was stirred/covered initially -> saves entire pot L'Kuli Alma!
  let chananStirred : ChananDropScenario :=
    { chananSplit with stirring := .stirredOrCoveredInitially }

  -- 3. Same scenario, EXCEPT pot was NEVER stirred or covered (Rema 92:2) -> rest of pot MUTAR!
  let chananNeverStirred : ChananDropScenario :=
    { chananSplit with stirring := .neverStirredOrCovered }

  -- 4. Same stirred-later scenario under Hefsed Merubah -> Rema side surfaces PosekBoundary!
  let chananHefsed : ChananDropScenario :=
    { chananSplit with hefsedMerubah := true }

  -- 5. Multi-ingredient soup pot with a whole insect (Beryah, even at 0mL volume in 5000mL soup!)
  let soupWithBeryah : CookedPot :=
    { ingredients := [
        ⟨"chicken broth", .permitted, 4000, false, false, false⟩,
        ⟨"vegetables",    .permitted, 1000, false, false, false⟩,
        ⟨"whole insect",  .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩
      ] }

  -- 6. SA YD 98:9: 59mL soup + 1mL blood + 1mL cheilev -> each joins heter (60mL >= 60*1) -> MUTAR!
  let soupTwoIssurim : CookedPot :=
    { ingredients := [
        ⟨"broth",   .permitted, 59, false, false, false⟩,
        ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩
      ] }

  -- 7. Nat bar Nat & Davar Charif utensils (YD 95–96, 103)
  let cleanBenYomoDairyPot : Utensil := ⟨.dairy, true, false⟩
  let cleanEinoBenYomoDairyPot : Utensil := ⟨.dairy, false, false⟩
  let cleanBenYomoTreifPot : Utensil := ⟨.nonKosherIssur .maachalosAsuros, true, false⟩
  let cleanEinoBenYomoTreifPot : Utensil := ⟨.nonKosherIssur .maachalosAsuros, false, false⟩

  -- 8. Multi-Siman compound composition via `combineVerdictTrees` (8 total axes across YD 87, 92, 95–96!)
  let compoundTwoDisputes : DisputeTree PsakResult :=
    combineVerdictTrees
      [ evalBasarBeChalavVerdictTree
          ⟨.ofTahor .flesh, .pareveSubstitute, true, .lchatchila⟩ (.eat (.cooked .fire)),
        evalChananRestOfPotTree chananSplit,
        evalEatCookedPareveWithTree cleanBenYomoDairyPot false .meat (.eatAlreadyCookedFood .lchatchila) ]

  let compoundDoraisaShortCircuit : DisputeTree PsakResult :=
    combineVerdictTrees
      ( (evalBasicKashrus porkInMilk (.eat (.cooked .fire))).map DisputeTree.leaf ++
        [ evalBasarBeChalavVerdictTree beefInMaleMilk (.eat (.cooked .fire)),
          evalChananRestOfPotTree chananSplit,
          evalEatCookedPareveWithTree cleanBenYomoDairyPot false .meat (.eatAlreadyCookedFood .lchatchila) ] )

  IO.println (renderResolution "S1. Pork cooked in kosher cow milk — EATING (YD 79 + 87:3 safety guarantee)"
    (evalResolution porkInMilk (.eat (.cooked .fire))))
  IO.println (renderResolution "S2. Pork cooked in kosher cow milk — HANA'AH (YD 87:3)"
    (evalResolution porkInMilk (.benefit (.cooked .fire))))
  IO.println (renderResolution "S3. Beef cooked in male animal milk (Chalav Zachar, YD 87:6)"
    (evalResolution beefInMaleMilk (.eat (.cooked .fire))))
  IO.println (renderResolution "S4. Beef cooked in raw cheese whey (Nesiuvai, YD 87:8 D'Oraisa vs D'Rabbanan split)"
    (evalResolution beefInRawWhey (.eat (.cooked .fire))))
  IO.println (renderResolution "A1. Non-kosher fat drop (2mL) on 50mL piece in 1000mL pot stirred later (YD 92:4)"
    (evalChananResolution chananSplit))
  IO.println (renderResolution "A2. Same drop, stirred/covered initially (YD 92:1–2)"
    (evalChananResolution chananStirred))
  IO.println (renderResolution "A2b. Same drop, NEVER stirred or covered (Rema 92:2 — rest of pot MUTAR)"
    (evalChananResolution chananNeverStirred))
  IO.println (renderResolution "A3. Same stirred-later drop with Hefsed Merubah (YD 92:4 Posek Boundary)"
    (evalChananResolution chananHefsed))
  IO.println (renderResolution "A4. 5000mL soup pot containing 0mL whole insect (Beryah, YD 100:1)"
    ⟨[⟨[], combineVerdicts [evalCookedPotBitul soupWithBeryah]⟩]⟩)
  IO.println (renderResolution "A4b. 59mL soup + 1mL blood + 1mL cheilev (SA YD 98:9 — distinct issurim join heter -> MUTAR)"
    ⟨[⟨[], combineVerdicts [evalCookedPotBitul soupTwoIssurim]⟩]⟩)
  IO.println (renderResolution "A5. Pareve pasta in clean Ben Yomo dairy pot, eaten with meat L'Chatchila (YD 95:2)"
    (evalNatBarNatResolution cleanBenYomoDairyPot false .meat (.eatAlreadyCookedFood .lchatchila)))
  IO.println (renderResolution "A6. Onions (Charif) in clean Ben Yomo dairy pot, eaten cold with meat B'Dieved (YD 95:2 / 96:1)"
    (evalNatBarNatResolution cleanBenYomoDairyPot true .meat (.eatAlreadyCookedFood .bdieved) false))
  IO.println (renderResolution "A7. Onions (Charif) in clean Eino Ben Yomo dairy pot, eaten with meat (YD 95:2 / 96:1 / 103:6)"
    (evalNatBarNatResolution cleanEinoBenYomoDairyPot true .meat (.eatAlreadyCookedFood .bdieved)))
  IO.println (renderResolution "A8. Pareve pasta in clean Ben Yomo Treif pot without 60x (Nat bar Nat d'Issura, YD 95:1)"
    (evalNatBarNatResolution cleanBenYomoTreifPot false .pareve (.eatAlreadyCookedFood .bdieved)))
  IO.println (renderResolution "A8b. Food ALREADY cooked in clean Eino Ben Yomo Treif pot (SA YD 103:5 — התבשיל מותר)"
    (evalNatBarNatResolution cleanEinoBenYomoTreifPot false .pareve (.eatAlreadyCookedFood .lchatchila)))
  IO.println (renderResolution "C1. Multi-Siman DisputeTree (YD 87 + 92 + 95): isolates 2 disputes, flags synthetic axis hybrid"
    compoundTwoDisputes.toResolution)
  IO.println (renderResolution "C2. Multi-Siman D'Oraisa Short-Circuit (YD 79 + 87:6 + 92:4 + 95:2): collapses 3 disputes to L'Kuli Alma"
    compoundDoraisaShortCircuit.toResolution)
