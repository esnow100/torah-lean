import Lean
import HalachaLib
import Tests.GoldenTeshuvos

/-!
# `Tests.AxiomAndShitaAudit` — Automatic Full-Environment Axiom Audit, Canonical *Posek* Profiles & Multi-Siman CLI

1. **Automatic Compile-Time Axiom Audit** (`Lean.collectAxioms` over the entire `Environment`):
   Scans EVERY theorem and definition in the `HalachaLib` and `Tests` namespaces automatically
   (including Siman 66, 79, 81, 87, 88, 89, 92, 95–96, 98–101, 103, Pipelines, `Lomdus.Siman89WaitingModels`,
   and all `Tests.GoldenTeshuvos` G1–G19)—no manual allowlist that can go stale!
   Fails compilation if ANY declaration depends on `sorryAx`, `Lean.trustCompiler`, or any custom axiom.
2. **Canonical *Posek* Profiles (`canonicalProfiles`, PR #5 Audit #13)**:
   Maps each multi-axis `HalachicPosition` across all 20 dispute axes (YD 87, 88, 89, 92, 95–96, 103)
   to recognized *Poskim* (`Mechaber / Sefard`, `Rema / Ashkenaz`, `Shach / Ashkenaz`, `Rambam / Rif`)
   and flags synthetic cross-shita combinations that no standard *Posek* holds simultaneously.
3. **Uniform Dispute-Driven CLI (`main`)**:
   Demonstrates Siman 87 (*Basar B'Chalav* + *BasicKashrus*), Siman 88 (*Table Heker*),
   Siman 89 (*Waiting Times & Cleansing*), *Chanan* (YD 92:2–4), Multi-Ingredient *Ta'aruvos*
   (YD 98–101), and *Nat bar Nat* + *Davar Charif* (YD 95–96, 103) through one uniform
   `HalachicResolution` renderer plus 4-part `PsakReceipt` Markdown/JSON/Diff output.
-/

open Lean
open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Siman88
open HalachaLib.YorehDeah.Siman92
open HalachaLib.Pipelines.PotBitul
open HalachaLib.Pipelines.UtensilTransfer

def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def isProjectDecl (nm : Name) : Bool :=
  let userNm := (privateToUserName? nm).getD nm
  (userNm.getRoot == `HalachaLib || userNm.getRoot == `Tests) &&
    !userNm.isInternal && !userNm.isInternalDetail

/-! ## Canonical *Posek* Profiles Across All 20 Dispute Axes (YD 87, 88, 89, 92, 95–96, 103) -/

private def siman88DisputeIds : List String :=
  [ disputeSingleDinerHeker.id
  , disputeStrictNonSiblingsRequireHeker.id
  , disputeUnusualDrinkingVesselHeker.id ]

private def siman89DisputeIds : List String :=
  [ YorehDeah.Siman89.disputeWaitSixHours.id
  , YorehDeah.Siman89.disputeOneHourVsTosafos.id
  , YorehDeah.Siman89.disputeHardCheeseWait.id
  , YorehDeah.Siman89.disputeTavshilShelBasar.id
  , YorehDeah.Siman89.disputeShamashHandwash.id
  , YorehDeah.Siman89.disputeKnifeNeitzah.id ]

private def buildCanonicalProfile
    (name : String)
    (s87 : Shita87)
    (s88 : Shita88)
    (s89 : YorehDeah.Siman89.Shita89)
    (chananOther natLch charifEino : Bool) : HalachicProfile :=
  { name := name
    valuation := fun id =>
      if id == disputeChananOnOtherIssurim.id then chananOther
      else if id == disputeNatBarNatLchatchila.id then natLch
      else if id == disputeCharifEinoBenYomo.id then charifEino
      else if id ∈ siman88DisputeIds then s88.toValuation id
      else if id ∈ siman89DisputeIds then s89.toValuation id
      else s87.toValuation id }

def profileMechaberSefard : HalachicProfile :=
  buildCanonicalProfile
    "Mechaber / Sefard"
    ShitaMechaber.bundle
    NamedPosek88.mechaberRemaShach.shita88
    YorehDeah.Siman89.NamedPosek89.mechaber.shita89
    false true true

def profileRemaAshkenaz : HalachicProfile :=
  buildCanonicalProfile
    "Rema / Ashkenaz"
    ShitaRema.bundle
    NamedPosek88.mechaberRemaShach.shita88
    YorehDeah.Siman89.NamedPosek89.remaStandard.shita89
    true false true

def profileShachAshkenaz : HalachicProfile :=
  buildCanonicalProfile
    "Shach / Ashkenaz"
    ShitaShach.bundle
    NamedPosek88.mechaberRemaShach.shita88
    YorehDeah.Siman89.NamedPosek89.shach.shita89
    true false true

def profileRambamRif : HalachicProfile :=
  buildCanonicalProfile
    "Rambam / Rif"
    ShitaRambamRif.bundle
    NamedPosek88.mechaberRemaShach.shita88
    YorehDeah.Siman89.NamedPosek89.mechaber.shita89
    false true false

def canonicalProfiles : List HalachicProfile :=
  [profileMechaberSefard, profileRemaAshkenaz, profileShachAshkenaz, profileRambamRif]

/-- **Trace-Guided Scalability, Short-Circuiting & Non-Empty Receipts Audit:**
1. Settled scenarios across Siman 87, 92, and 95 incur **0 branches** (`branchCount = 0`).
2. Composing all 3 Simanim where 2 axes are active produces only those 2 active disputes
   (3 minimal path-sensitive positions in full sensitivity mode, with non-empty citation receipts).
3. Composing a *D'Oraisa* prohibition with 3 downstream contested modules collapses
   stepwise to `branchCount = 0` (*L'Kuli Alma* `ASSUR (D'Oraisa)`) and retains ONLY
   the 2 unanimous `BasicKashrus` citation receipts (zero leaked one-sided citations). -/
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

/-- **Canonical *Posek* Profile Filtering (PR #5 Audit #13):**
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

/-- **Phase 1 Receipt, Fine-Grained Severity & Blind-Audit Regression Suite:**
1. Blood in milk eating surfaces `.assurFloor (.doraisa .kares)` (strictly higher than pork's `.lav`).
2. Rennet *Zeh V'Zeh Gorem* with `.safek` sufficiency + 60× milk surfaces `.needsPosek (some (.doraisa .lav))`.
3. Pork in milk *hana'ah* surfaces `.mutarScoped` (NEVER an unqualified `MUTAR`).
4. Zero forbidden rennet volume with `.vadaiFalse` returns `.mutarScoped` (`SA.YD.87.11.zero`). -/
theorem Tests.phase1_siman87_severity_and_status_audit :
    let porkInMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let bloodInMilk : FoodMixture :=
      ⟨.behemahTehorah .shor .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let rPorkEat := evalSiman87Receipt "pork-eat" porkInMilk (.eat (.cooked .fire))
    let rPorkBen := evalSiman87Receipt "pork-ben" porkInMilk (.benefit (.cooked .fire))
    let rBloodEat := evalSiman87Receipt "blood-eat" bloodInMilk (.eat (.cooked .fire))
    let rRennetSafek := evalSiman87RennetReceipt "rennet-safek" .forbiddenStomachSkinNeveilah 1000 10 true .safek
    let rRennetZero := evalSiman87RennetReceipt "rennet-zero" .forbiddenStomachSkinNeveilah 1000 0 true .vadaiFalse
    (rPorkEat.positions.map (·.status)) = [.assurFloor (.doraisa .lav)] ∧
    (rBloodEat.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    (rPorkBen.positions.map (·.status)) = [.mutarScoped] ∧
    (rRennetSafek.positions.map (·.status)) = [.needsPosek (some (.doraisa .lav))] ∧
    (rRennetZero.positions.map (·.status)) = [.mutarScoped] := by
  decide

/-- **H1 & M4 Regression (*M'Mah Nafshach*):**
Chicken + raw whey collapses *L'Kuli Alma* while preserving all 3 module derivations via
`Core.kuli_alma_convergence` (never dropping Siman 87), and beef + raw whey eaten cold
collapses *L'Kuli Alma* (`isKuliAlma = true`). -/
theorem Tests.phase1_siman87_mmah_nafshach_and_kuli_alma_audit :
    let chickenRawWhey : FoodMixture :=
      ⟨.ofTahor .flesh, .rawWheyNesiuvai, false, .bdieved⟩
    let beefRawWheyCold : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .rawWheyNesiuvai, false, .bdieved⟩
    let rChickenWhey := evalSiman87Receipt "chicken-whey" chickenRawWhey (.eat (.cooked .fire))
    let rBeefWheyCold := evalSiman87Receipt "beef-whey-cold" beefRawWheyCold (.eat .cold)
    rChickenWhey.isKuliAlma = true ∧
    (rChickenWhey.positions.map (fun p => p.derivations.length)) = [3] ∧
    "Core.kuli_alma_convergence" ∈ (rChickenWhey.positions.flatMap (fun p => p.derivations.flatMap DerivationNode.collectRuleIds)) ∧
    rBeefWheyCold.isKuliAlma = true := by
  decide

set_option maxRecDepth 4096 in
theorem Tests.phase1_siman87_receipt_diff_audit :
    let porkInMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
    let almondNoHeker : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩
    let almondWithHeker : FoodMixture :=
      ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, true, .lchatchila⟩
    let rPorkEat := evalSiman87Receipt "pork-eat" porkInMilk (.eat (.cooked .fire))
    let rAlmondNo := evalSiman87Receipt "almond-no" almondNoHeker (.eat (.cooked .fire))
    let rAlmondYes := evalSiman87Receipt "almond-yes" almondWithHeker (.eat (.cooked .fire))
    (diffReceipts rAlmondNo rAlmondYes).hasChanges = true ∧
    (diffReceipts rAlmondNo rAlmondNo).hasChanges = false ∧
    (diffReceipts rPorkEat { rPorkEat with taintReasons := ["partial-scope"] }).hasChanges = true := by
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

  -- 8. Multi-Siman compound composition via `combineVerdictTrees`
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
  IO.println (renderResolution "S5. Eating dairy 90min after meat with Birkas HaMazon (YD 89:1)"
    (YorehDeah.Siman89.evalAfterMeatResolution
      { priorMeat := .solidMeatLivestockOrChayah, minutesElapsed := 90,
        clearedAndBentched := true, didKinuach := true, didHadachah := true }))
  IO.println (renderResolution "A1. Non-kosher fat drop (2mL) on 50mL piece in 1000mL pot stirred later (YD 92:4)"
    (evalChananResolution chananSplit))
  IO.println (renderResolution "A2. Same drop, stirred/covered initially (YD 92:2)"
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

  -- Phase 1 Showcase: Proof-Carrying Siman 87 Teshuvah Receipts (Markdown + JSON + Diff)
  let bloodInMilk : FoodMixture :=
    ⟨.behemahTehorah .shor .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩
  let almondNoHeker : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let almondWithHeker : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, true, .lchatchila⟩

  let rPorkEat := evalSiman87Receipt "R1. Pork cooked in kosher cow milk — EATING" porkInMilk (.eat (.cooked .fire))
  let rBloodEat := evalSiman87Receipt "R2. Cow blood cooked in kosher cow milk — EATING (Kares vs. Lav rung)" bloodInMilk (.eat (.cooked .fire))
  let rMaleMilk := evalSiman87Receipt "R3. Beef cooked in male animal milk (Chalav Zachar, YD 87:6)" beefInMaleMilk (.eat (.cooked .fire))
  let rAlmondNoHeker := evalSiman87Receipt "R4a. Beef cooked in almond milk WITHOUT Heker (Rema YD 87:3)" almondNoHeker (.eat (.cooked .fire))
  let rAlmondWithHeker := evalSiman87Receipt "R4b. Beef cooked in almond milk WITH visible almonds Heker (Rema YD 87:3)" almondWithHeker (.eat (.cooked .fire))
  let rRennetSafek := evalSiman87RennetReceipt "R5. Cheese set with neveilah rennet + permitted coagulant (Safek sufficiency, 60x met — YD 87:11)"
    .forbiddenStomachSkinNeveilah 1000 10 true .safek

  IO.println "\n==================== PHASE 1: PROOF-CARRYING TESHUVAH RECEIPTS (SIMAN 87) ====================\n"
  IO.println rPorkEat.renderMarkdown
  IO.println ""
  IO.println rBloodEat.renderMarkdown
  IO.println ""
  IO.println rMaleMilk.renderMarkdown
  IO.println ""
  IO.println rRennetSafek.renderMarkdown
  IO.println ""
  IO.println (diffReceipts rAlmondNoHeker rAlmondWithHeker).renderMarkdown
  IO.println "\n--- Canonical JSON Receipt (R2: Blood in Milk — Kares Rung) ---"
  IO.println rBloodEat.renderJson
