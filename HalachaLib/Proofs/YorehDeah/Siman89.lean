import HalachaLib.Spec.YorehDeah.Siman89
import HalachaLib.Text.YorehDeah.Siman89

/-!
# `HalachaLib.Proofs.YorehDeah.Siman89` — Derivations, DisputeTrees, Soundness Proofs & Receipts (YD 89:1–4)

All proof machinery, *shita* namespaces, `CertifiedStep` & trace-guided `DisputeTree` builders,
4-part `PsakReceipt` entrypoints (`evalAfterMeatReceipt`, `evalAfterDairyReceipt`,
`evalSurfaceOrKnifeReceipt`), `HalachicResolution`s, tier-ceiling / *L'Kuli Alma* / *machlokes*
theorems, and tree-soundness proofs for SA & Rema YD 89:1–4 + Shach + Taz.
-/

namespace HalachaLib.YorehDeah.Siman89

open HalachaLib

/-! ## 1. Named *Shita* Namespaces -/

namespace ShitaMechaber
scoped instance instWaitSix      : WaitSixHoursAfterMeatRule := ⟨true⟩
scoped instance instOneHour      : OneHourMinhagVsTosafosRule := ⟨true⟩
scoped instance instHardCheese   : HardCheeseRequiresWaitRule := ⟨false⟩
scoped instance instTavshilBasar : TavshilShelBasarRequiresWaitRule := ⟨false⟩
scoped instance instShamash      : ShamashRequiresHandwashRule := ⟨false⟩
scoped instance instKnifeNeitzah : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
def bundle : Shita89 := NamedPosek89.mechaber.shita89
end ShitaMechaber

namespace ShitaRemaStandard
scoped instance instWaitSix      : WaitSixHoursAfterMeatRule := ⟨true⟩
scoped instance instOneHour      : OneHourMinhagVsTosafosRule := ⟨true⟩
scoped instance instHardCheese   : HardCheeseRequiresWaitRule := ⟨true⟩
scoped instance instTavshilBasar : TavshilShelBasarRequiresWaitRule := ⟨true⟩
scoped instance instShamash      : ShamashRequiresHandwashRule := ⟨false⟩
scoped instance instKnifeNeitzah : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
def bundle : Shita89 := NamedPosek89.remaStandard.shita89
end ShitaRemaStandard

namespace ShitaRemaOneHour
scoped instance instWaitSix      : WaitSixHoursAfterMeatRule := ⟨false⟩
scoped instance instOneHour      : OneHourMinhagVsTosafosRule := ⟨true⟩
scoped instance instHardCheese   : HardCheeseRequiresWaitRule := ⟨true⟩
scoped instance instTavshilBasar : TavshilShelBasarRequiresWaitRule := ⟨true⟩
scoped instance instShamash      : ShamashRequiresHandwashRule := ⟨false⟩
scoped instance instKnifeNeitzah : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
def bundle : Shita89 := NamedPosek89.remaOneHour.shita89
end ShitaRemaOneHour

namespace ShitaTosafos
scoped instance instWaitSix      : WaitSixHoursAfterMeatRule := ⟨false⟩
scoped instance instOneHour      : OneHourMinhagVsTosafosRule := ⟨false⟩
scoped instance instHardCheese   : HardCheeseRequiresWaitRule := ⟨false⟩
scoped instance instTavshilBasar : TavshilShelBasarRequiresWaitRule := ⟨false⟩
scoped instance instShamash      : ShamashRequiresHandwashRule := ⟨false⟩
scoped instance instKnifeNeitzah : KnifeNeitzahPermitsInPracticeRule := ⟨true⟩
def bundle : Shita89 := NamedPosek89.tosafos.shita89
end ShitaTosafos

namespace ShitaShach
scoped instance instWaitSix      : WaitSixHoursAfterMeatRule := ⟨true⟩
scoped instance instOneHour      : OneHourMinhagVsTosafosRule := ⟨true⟩
scoped instance instHardCheese   : HardCheeseRequiresWaitRule := ⟨true⟩
scoped instance instTavshilBasar : TavshilShelBasarRequiresWaitRule := ⟨true⟩
scoped instance instShamash      : ShamashRequiresHandwashRule := ⟨true⟩
scoped instance instKnifeNeitzah : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
def bundle : Shita89 := NamedPosek89.shach.shita89
end ShitaShach

/-! ## 2. Primary Anchor Mapping & `CertifiedStep` Builders -/

/-- Primary `SourceAnchor` for any `Siman89Outcome` (Rule A exhaustive). -/
def Siman89Outcome.toAnchor : Siman89Outcome → SourceAnchor
  | .noPriorConflictPermitted                     => Seif01.anchorNoConflict
  | .afterMeatWaitSatisfiedPermitted              => Seif01.anchorSixHoursSatisfied
  | .afterMeatOneHourSatisfiedRema                => Seif01.anchorOneHourSatisfiedRema
  | .afterMeatTosafosImmediatePermitted           => Seif01.anchorTosafosImmediateOk
  | .afterMeatWaitInsufficientForbidden           => Seif01.anchorWaitInsufficient
  | .afterMeatMissingBentchingForOneHourForbidden => Seif01.anchorOneHourNeedsBentching
  | .afterMeatBetweenTeethUnremovedForbidden      => Seif01.anchorMeatBetweenTeeth
  | .afterMeatBetweenTeethNeedsRinseForbidden     => Seif01.anchorTeethRemovalNeedsRinse
  | .pareveInMeatPotNoWaitPermitted               => Seif03.anchorPareveInMeatPotOk
  | .meatTavshilStrictWaitRequiredForbidden       => Seif03.anchorMeatTavshilWaitAssur
  | .meatTavshilSAHandwashSatisfiedPermitted      => Seif03.anchorMeatTavshilSAOk
  | .meatTavshilSAHandwashMissingForbidden        => Seif03.anchorMeatTavshilSANeedsHands
  | .afterSoftDairyPoultryExemptPermitted         => Seif02.anchorPoultryAfterSoftDairyExempt
  | .afterSoftDairyClearsValidPermitted           => Seif02.anchorSoftDairyClearsValid
  | .afterSoftDairyNeedsHandWashOrInspectionForbidden => Seif02.anchorSoftDairyNeedsHands
  | .afterSoftDairyNeedsValidKinuachForbidden     => Seif02.anchorSoftDairyNeedsKinuach
  | .afterSoftDairyNeedsHadachahForbidden         => Seif02.anchorSoftDairyNeedsHadachah
  | .afterHardCheeseWaitSatisfiedPermitted        => Seif02.anchorHardCheeseWaitOk
  | .afterHardCheeseWaitInsufficientForbidden     => Seif02.anchorHardCheeseWaitAssur
  | .afterHardCheeseLenientClearsPermitted        => Seif02.anchorHardCheeseLenientOk
  | .afterDairyTavshilHandwashPermitted           => Seif03.anchorDairyTavshilOk
  | .afterDairyTavshilHandwashMissingForbidden    => Seif03.anchorDairyTavshilNeedsHands
  | .shamashServerExemptRemaPermitted             => Seif03.anchorShamashExempt
  | .shamashServerMustWashShachForbidden          => Seif03.anchorShamashMustWash
  | .tableBreadClearedPermitted                   => Seif04.anchorBreadClearedOk
  | .tableBreadUncleanForbidden                   => Seif04.anchorBreadUncleanAssur
  | .tableclothCleanPermitted                     => Seif04.anchorTableclothCleanOk
  | .tableclothReusedForbidden                    => Seif04.anchorTableclothReusedAssur
  | .knifeNeitzahPermittedIkkarHadin              => Seif04.anchorKnifeNeitzahOk
  | .knifeDedicatedCustomForbidden                => Seif04.anchorKnifeCustomAssur

private def mkSiman89Step
    (facts : List (String × String))
    (out : Siman89Outcome)
    (disputes : List DisputeSide) : CertifiedStep :=
  let v := out.toScopedVerdict
  let anc := out.toAnchor
  let findings : List IssurFinding :=
    match v with
    | .applies iss _ _ =>
      [{ issur := iss, severity := .derabanan, anchor := anc }]
    | .notApplicable _ _ | .needsPosek _ _ _ _ => []
  { verdict    := v
    findings   := findings
    derivation := .node anc.id anc.principle anc facts disputes [] }

private def afterMeatDisputesUsed
    [sixRule : WaitSixHoursAfterMeatRule] [oneRule : OneHourMinhagVsTosafosRule]
    [tavRule : TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) : List DisputeSide :=
  let waitDisputes : List DisputeSide :=
    if sc.meatBetweenTeethRemaining || (sc.removedMeatFromTeeth && !sc.rinsedAfterRemovingTeethMeat) then []
    else if sixRule.requiresSixHours then [⟨disputeWaitSixHours, true⟩]
    else [⟨disputeWaitSixHours, false⟩, ⟨disputeOneHourVsTosafos, oneRule.requiresOneHour⟩]
  match sc.priorMeat with
  | .none | .pareveCookedInMeatPot => []
  | .solidMeatLivestockOrChayah | .solidMeatPoultry | .chewedMeatForInfant | .meatFat => waitDisputes
  | .meatDishOrBroth =>
    ⟨disputeTavshilShelBasar, tavRule.requiresWait⟩ :: (if tavRule.requiresWait then waitDisputes else [])

private def afterDairyDisputesUsed
    [sixRule : WaitSixHoursAfterMeatRule] [oneRule : OneHourMinhagVsTosafosRule]
    [hardRule : HardCheeseRequiresWaitRule] [shamashRule : ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario) : List DisputeSide :=
  if sc.isServerShamashOnly then
    if !sc.touchedByHand || sc.hands == .washedWithWater then []
    else [⟨disputeShamashHandwash, shamashRule.requiresWash⟩]
  else
    match sc.priorDairy with
    | .none | .softCheeseOrMilk | .dairyDishTavshil => []
    | .hardAgedCheese =>
      if hardRule.requiresWait then
        if sixRule.requiresSixHours then
          [⟨disputeHardCheeseWait, true⟩, ⟨disputeWaitSixHours, true⟩]
        else
          [⟨disputeHardCheeseWait, true⟩, ⟨disputeWaitSixHours, false⟩,
           ⟨disputeOneHourVsTosafos, oneRule.requiresOneHour⟩]
      else
        [⟨disputeHardCheeseWait, false⟩]

private def surfaceOrKnifeDisputesUsed
    [neitzahRule : KnifeNeitzahPermitsInPracticeRule]
    (q : SurfaceOrKnifeQuery) : List DisputeSide :=
  match q with
  | .leftoverDairyBreadOnTableBeforeMeat _ | .eatOppositeOnUsedTablecloth _ => []
  | .cutColdOppositeFoodWithUsedKnife stuck | .cutBreadForDairyWithMeatKnife stuck =>
    if stuck then [⟨disputeKnifeNeitzah, neitzahRule.permitsInPractice⟩] else []

/-! ## 3. Trace-Guided `DisputeTree`, `HalachicResolution` & 4-Part `PsakReceipt` Entrypoints -/

private def deriveAfterMeatWaitStepTree (sc : AfterMeatScenario) (tav : Bool) : DisputeTree CertifiedStep :=
  if sc.meatBetweenTeethRemaining || (sc.removedMeatFromTeeth && !sc.rinsedAfterRemovingTeethMeat) then
    letI : WaitSixHoursAfterMeatRule := ⟨true⟩
    letI : OneHourMinhagVsTosafosRule := ⟨true⟩
    letI : TavshilShelBasarRequiresWaitRule := ⟨tav⟩
    .leaf (mkSiman89Step sc.toScenarioFacts (evalAfterMeatOutcome sc) (afterMeatDisputesUsed sc))
  else do
    let sixOk ← DisputeTree.ask disputeWaitSixHours
    if sixOk then
      letI : WaitSixHoursAfterMeatRule := ⟨true⟩
      letI : OneHourMinhagVsTosafosRule := ⟨true⟩
      letI : TavshilShelBasarRequiresWaitRule := ⟨tav⟩
      pure (mkSiman89Step sc.toScenarioFacts (evalAfterMeatOutcome sc) (afterMeatDisputesUsed sc))
    else do
      let oneOk ← DisputeTree.ask disputeOneHourVsTosafos
      letI : WaitSixHoursAfterMeatRule := ⟨false⟩
      letI : OneHourMinhagVsTosafosRule := ⟨oneOk⟩
      letI : TavshilShelBasarRequiresWaitRule := ⟨tav⟩
      pure (mkSiman89Step sc.toScenarioFacts (evalAfterMeatOutcome sc) (afterMeatDisputesUsed sc))

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 89:1 & 89:3 (dairy after meat). -/
def deriveAfterMeatStepTree (sc : AfterMeatScenario) : DisputeTree CertifiedStep :=
  match sc.priorMeat with
  | .none | .pareveCookedInMeatPot =>
    letI : WaitSixHoursAfterMeatRule := ⟨true⟩
    letI : OneHourMinhagVsTosafosRule := ⟨true⟩
    letI : TavshilShelBasarRequiresWaitRule := ⟨true⟩
    .leaf (mkSiman89Step sc.toScenarioFacts (evalAfterMeatOutcome sc) (afterMeatDisputesUsed sc))
  | .solidMeatLivestockOrChayah | .solidMeatPoultry | .chewedMeatForInfant | .meatFat =>
    deriveAfterMeatWaitStepTree sc true
  | .meatDishOrBroth => do
    let tavWait ← DisputeTree.ask disputeTavshilShelBasar
    if tavWait then
      deriveAfterMeatWaitStepTree sc true
    else
      letI : WaitSixHoursAfterMeatRule := ⟨true⟩
      letI : OneHourMinhagVsTosafosRule := ⟨true⟩
      letI : TavshilShelBasarRequiresWaitRule := ⟨false⟩
      pure (mkSiman89Step sc.toScenarioFacts (evalAfterMeatOutcome sc) (afterMeatDisputesUsed sc))

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 89:2–3 (meat after dairy / *shamash*). -/
def deriveAfterDairyStepTree (sc : AfterDairyScenario) : DisputeTree CertifiedStep :=
  if sc.isServerShamashOnly then
    if !sc.touchedByHand || sc.hands == .washedWithWater then
      letI : WaitSixHoursAfterMeatRule := ⟨true⟩
      letI : OneHourMinhagVsTosafosRule := ⟨true⟩
      letI : HardCheeseRequiresWaitRule := ⟨true⟩
      letI : ShamashRequiresHandwashRule := ⟨false⟩
      .leaf (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))
    else do
      let shWash ← DisputeTree.ask disputeShamashHandwash
      letI : WaitSixHoursAfterMeatRule := ⟨true⟩
      letI : OneHourMinhagVsTosafosRule := ⟨true⟩
      letI : HardCheeseRequiresWaitRule := ⟨true⟩
      letI : ShamashRequiresHandwashRule := ⟨shWash⟩
      pure (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))
  else match sc.priorDairy with
    | .none | .softCheeseOrMilk | .dairyDishTavshil =>
      letI : WaitSixHoursAfterMeatRule := ⟨true⟩
      letI : OneHourMinhagVsTosafosRule := ⟨true⟩
      letI : HardCheeseRequiresWaitRule := ⟨true⟩
      letI : ShamashRequiresHandwashRule := ⟨false⟩
      .leaf (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))
    | .hardAgedCheese => do
      let hardWait ← DisputeTree.ask disputeHardCheeseWait
      if !hardWait then
        letI : WaitSixHoursAfterMeatRule := ⟨true⟩
        letI : OneHourMinhagVsTosafosRule := ⟨true⟩
        letI : HardCheeseRequiresWaitRule := ⟨false⟩
        letI : ShamashRequiresHandwashRule := ⟨false⟩
        pure (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))
      else do
        let sixOk ← DisputeTree.ask disputeWaitSixHours
        if sixOk then
          letI : WaitSixHoursAfterMeatRule := ⟨true⟩
          letI : OneHourMinhagVsTosafosRule := ⟨true⟩
          letI : HardCheeseRequiresWaitRule := ⟨true⟩
          letI : ShamashRequiresHandwashRule := ⟨false⟩
          pure (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))
        else do
          let oneOk ← DisputeTree.ask disputeOneHourVsTosafos
          letI : WaitSixHoursAfterMeatRule := ⟨false⟩
          letI : OneHourMinhagVsTosafosRule := ⟨oneOk⟩
          letI : HardCheeseRequiresWaitRule := ⟨true⟩
          letI : ShamashRequiresHandwashRule := ⟨false⟩
          pure (mkSiman89Step sc.toScenarioFacts (evalAfterDairyOutcome sc) (afterDairyDisputesUsed sc))

/-- Trace-guided `DisputeTree CertifiedStep` for SA & Rema YD 89:4 (bread, tablecloth, knives). -/
def deriveSurfaceOrKnifeStepTree (q : SurfaceOrKnifeQuery) : DisputeTree CertifiedStep :=
  match q with
  | .leftoverDairyBreadOnTableBeforeMeat _ | .eatOppositeOnUsedTablecloth _ =>
    letI : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
    .leaf (mkSiman89Step q.toScenarioFacts (evalSurfaceOrKnifeOutcome q) (surfaceOrKnifeDisputesUsed q))
  | .cutColdOppositeFoodWithUsedKnife stuck | .cutBreadForDairyWithMeatKnife stuck =>
    if !stuck then
      letI : KnifeNeitzahPermitsInPracticeRule := ⟨false⟩
      .leaf (mkSiman89Step q.toScenarioFacts (evalSurfaceOrKnifeOutcome q) (surfaceOrKnifeDisputesUsed q))
    else do
      let permits ← DisputeTree.ask disputeKnifeNeitzah
      letI : KnifeNeitzahPermitsInPracticeRule := ⟨permits⟩
      pure (mkSiman89Step q.toScenarioFacts (evalSurfaceOrKnifeOutcome q) (surfaceOrKnifeDisputesUsed q))

def evalAfterMeatVerdictTree (sc : AfterMeatScenario) : DisputeTree ScopedVerdict :=
  (deriveAfterMeatStepTree sc).map (·.verdict)

def evalAfterDairyVerdictTree (sc : AfterDairyScenario) : DisputeTree ScopedVerdict :=
  (deriveAfterDairyStepTree sc).map (·.verdict)

def evalSurfaceOrKnifeVerdictTree (q : SurfaceOrKnifeQuery) : DisputeTree ScopedVerdict :=
  (deriveSurfaceOrKnifeStepTree q).map (·.verdict)

def evalAfterMeatResolution (sc : AfterMeatScenario) : HalachicResolution :=
  (combineVerdictTrees [evalAfterMeatVerdictTree sc]).toResolution

def evalAfterDairyResolution (sc : AfterDairyScenario) : HalachicResolution :=
  (combineVerdictTrees [evalAfterDairyVerdictTree sc]).toResolution

def evalSurfaceOrKnifeResolution (q : SurfaceOrKnifeQuery) : HalachicResolution :=
  (combineVerdictTrees [evalSurfaceOrKnifeVerdictTree q]).toResolution

/-- **4-Part `PsakReceipt` Entrypoint — Dairy After Meat / Broth / Fat / Pot (SA & Rema YD 89:1, 89:3).** -/
def evalAfterMeatReceipt (title : String) (sc : AfterMeatScenario) : PsakReceipt :=
  composeCompoundReceipt title sc.toScenarioFacts [deriveAfterMeatStepTree sc]
    siman89CheckedDomains siman89UncheckedDomains siman89AssumedMetzius

/-- **4-Part `PsakReceipt` Entrypoint — Meat After Dairy / Hard Cheese / *Shamash* (SA & Rema YD 89:2–3).** -/
def evalAfterDairyReceipt (title : String) (sc : AfterDairyScenario) : PsakReceipt :=
  composeCompoundReceipt title sc.toScenarioFacts [deriveAfterDairyStepTree sc]
    siman89CheckedDomains siman89UncheckedDomains siman89AssumedMetzius

/-- **4-Part `PsakReceipt` Entrypoint — Bread, Tablecloth & Knives (SA & Rema YD 89:4).** -/
def evalSurfaceOrKnifeReceipt (title : String) (q : SurfaceOrKnifeQuery) : PsakReceipt :=
  composeCompoundReceipt title q.toScenarioFacts [deriveSurfaceOrKnifeStepTree q]
    siman89CheckedDomains siman89UncheckedDomains siman89AssumedMetzius

/-! ## 4. Soundness, Tier-Ceiling, *L'Kuli Alma*, & *Machlokes* Theorems -/

/-- Every prohibition in SA & Rema YD Siman 89 is strictly *D'Rabbanan* (never *D'Oraisa*). -/
theorem outcome_never_doraisa (o : Siman89Outcome) :
    o.toScopedVerdict.floorRuling ≠ .assur .doraisa := by
  cases o <;> decide

theorem afterMeat_never_doraisa
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule] [TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) :
    (evalAfterMeatVerdict sc).floorRuling ≠ .assur .doraisa :=
  outcome_never_doraisa _

theorem afterDairy_never_doraisa
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario) :
    (evalAfterDairyVerdict sc).floorRuling ≠ .assur .doraisa :=
  outcome_never_doraisa _

theorem surfaceOrKnife_never_doraisa
    [KnifeNeitzahPermitsInPracticeRule] (q : SurfaceOrKnifeQuery) :
    (evalSurfaceOrKnifeVerdict q).floorRuling ≠ .assur .doraisa :=
  outcome_never_doraisa _

/-- **SA YD 89:1 (*L'Kuli Alma*):** Unremoved meat between the teeth forbids dairy even after 1000 minutes. -/
theorem meat_between_teeth_forbidden_lkuli_alma
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule] [TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario)
    (hmeat : sc.priorMeat = .solidMeatLivestockOrChayah ∨ sc.priorMeat = .solidMeatPoultry ∨
             sc.priorMeat = .chewedMeatForInfant ∨ sc.priorMeat = .meatFat)
    (hteeth : sc.meatBetweenTeethRemaining = true) :
    (evalAfterMeatVerdict sc).floorRuling = .assur .derabanan := by
  rcases hmeat with h | h | h | h <;>
    simp [evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
          Seif01.seif_89_1_afterMeat, h, hteeth, Siman89Outcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- **Rema YD 89:3 (*L'Kuli Alma*):** Pareve cooked in a meat pot (no actual meat) needs NO wait before dairy. -/
theorem pareve_in_meat_pot_no_wait_lkuli_alma
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule] [TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) (hp : sc.priorMeat = .pareveCookedInMeatPot) :
    (evalAfterMeatVerdict sc).floorRuling = .mutar := by
  simp [evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
        hp, Siman89Outcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- **SA YD 89:2 (*L'Kuli Alma*):** Eating poultry after soft cheese/milk needs NO *kinuach*, *hadachah*, or handwashing. -/
theorem poultry_after_soft_dairy_exempt_lkuli_alma
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario)
    (hns : sc.isServerShamashOnly = false)
    (hd : sc.priorDairy = .softCheeseOrMilk)
    (hm : sc.nextMeat = .poultry) :
    (evalAfterDairyVerdict sc).floorRuling = .mutar := by
  simp [evalAfterDairyVerdict, evalAfterDairyOutcome, Seif02.seif_89_2_afterDairy,
        hns, hd, hm, Siman89Outcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- **SA YD 89:2 (*L'Kuli Alma*):** Flour, dates, or leafy vegetables are INVALID for *kinuach* before livestock/chayah meat. -/
theorem invalid_kinuach_dates_forbidden_lkuli_alma
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario)
    (hns : sc.isServerShamashOnly = false)
    (hd : sc.priorDairy = .softCheeseOrMilk)
    (hm : sc.nextMeat = .livestockOrChayah)
    (hh : sc.hands = .washedWithWater)
    (hk : sc.kinuach = .flourDatesOrLeafyVeg) :
    (evalAfterDairyVerdict sc).floorRuling = .assur .derabanan := by
  simp [evalAfterDairyVerdict, evalAfterDairyOutcome, Seif02.seif_89_2_afterDairy,
        Seif02.handsCleanForMeatAfterDairy, Seif02.validKinuachFood,
        hns, hd, hm, hh, hk, Siman89Outcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- **SA YD 89:2 (*L'Kuli Alma*):** Inspecting hands at night is insufficient before livestock meat after cheese. -/
theorem night_inspection_insufficient_lkuli_alma
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario)
    (hns : sc.isServerShamashOnly = false)
    (hd : sc.priorDairy = .softCheeseOrMilk)
    (hm : sc.nextMeat = .livestockOrChayah)
    (hh : sc.hands = .inspectedCleanNighttime) :
    (evalAfterDairyVerdict sc).floorRuling = .assur .derabanan := by
  simp [evalAfterDairyVerdict, evalAfterDairyOutcome, Seif02.seif_89_2_afterDairy,
        Seif02.handsCleanForMeatAfterDairy,
        hns, hd, hm, hh, Siman89Outcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- **Rema YD 89:1 (*One-Hour Custom*):** Waiting 1 hour WITHOUT *Birkas HaMazon* is forbidden even under `ShitaRemaOneHour`. -/
theorem rema_one_hour_without_bentching_forbidden :
    letI := ShitaRemaOneHour.instWaitSix
    letI := ShitaRemaOneHour.instOneHour
    letI := ShitaRemaOneHour.instTavshilBasar
    (evalAfterMeatVerdict
      { priorMeat := .solidMeatLivestockOrChayah
        minutesElapsed := 90
        clearedAndBentched := false }).floorRuling = .assur .derabanan := by
  decide

/-- **SA YD 89:1 vs. Rema 1-Hour vs. Tosafos:** Concrete *machlokes* at 90 minutes with *Birkas HaMazon*. -/
theorem after_meat_90min_bentched_machlokes :
    let sc : AfterMeatScenario :=
      { priorMeat := .solidMeatLivestockOrChayah
        minutesElapsed := 90
        clearedAndBentched := true
        didKinuach := true
        didHadachah := true }
    (letI := ShitaMechaber.instWaitSix; letI := ShitaMechaber.instOneHour; letI := ShitaMechaber.instTavshilBasar
      (evalAfterMeatVerdict sc).floorRuling = .assur .derabanan) ∧
    (letI := ShitaRemaOneHour.instWaitSix; letI := ShitaRemaOneHour.instOneHour; letI := ShitaRemaOneHour.instTavshilBasar
      (evalAfterMeatVerdict sc).floorRuling = .mutar) ∧
    (letI := ShitaTosafos.instWaitSix; letI := ShitaTosafos.instOneHour; letI := ShitaTosafos.instTavshilBasar
      (evalAfterMeatVerdict sc).floorRuling = .mutar) ∧
    (evalAfterMeatReceipt "YD 89:1 90min Bentched" sc).isKuliAlma = false := by
  decide

/-- **Rema YD 89:2 vs. Mechaber:** Hard aged cheese before poultry splits Rema (`ASSUR`) vs. Mechaber (`MUTAR` with cleansers). -/
theorem hard_cheese_before_poultry_machlokes :
    let sc : AfterDairyScenario :=
      { priorDairy := .hardAgedCheese
        nextMeat := .poultry
        minutesElapsed := 30
        hands := .washedWithWater
        kinuach := .breadOrValidSolid
        hadachahWaterOrWine := true }
    (letI := ShitaRemaStandard.instWaitSix; letI := ShitaRemaStandard.instOneHour
     letI := ShitaRemaStandard.instHardCheese; letI := ShitaRemaStandard.instShamash
      (evalAfterDairyVerdict sc).floorRuling = .assur .derabanan) ∧
    (letI := ShitaMechaber.instWaitSix; letI := ShitaMechaber.instOneHour
     letI := ShitaMechaber.instHardCheese; letI := ShitaMechaber.instShamash
      (evalAfterDairyVerdict sc).floorRuling = .mutar) ∧
    (evalAfterDairyReceipt "YD 89:2 Hard Cheese Before Poultry" sc).isKuliAlma = false := by
  decide

/-- **Rema YD 89:3 vs. Strict SA 89:3:** Meat broth (*tavshil shel basar*) before cheese splits Rema (`ASSUR`) vs. strict SA (`MUTAR` after handwash). -/
theorem meat_tavshil_machlokes :
    let sc : AfterMeatScenario :=
      { priorMeat := .meatDishOrBroth
        nextDairy := .actualCheeseOrMilk
        minutesElapsed := 15
        handsWashed := true }
    (letI := ShitaRemaStandard.instWaitSix; letI := ShitaRemaStandard.instOneHour; letI := ShitaRemaStandard.instTavshilBasar
      (evalAfterMeatVerdict sc).floorRuling = .assur .derabanan) ∧
    (letI := ShitaMechaber.instWaitSix; letI := ShitaMechaber.instOneHour; letI := ShitaMechaber.instTavshilBasar
      (evalAfterMeatVerdict sc).floorRuling = .mutar) ∧
    (evalAfterMeatReceipt "YD 89:3 Meat Broth" sc).isKuliAlma = false := by
  decide

/-- **Shach YD 89:3 s.k. 21 vs. Rema:** Unwashed server (*shamash*) touching food splits Shach (`ASSUR`) vs. Rema (`MUTAR`). -/
theorem shamash_server_machlokes :
    let sc : AfterDairyScenario :=
      { priorDairy := .dairyDishTavshil
        nextMeat := .livestockOrChayah
        hands := .unwashedUninspected
        touchedByHand := true
        isServerShamashOnly := true }
    (letI := ShitaShach.instWaitSix; letI := ShitaShach.instOneHour
     letI := ShitaShach.instHardCheese; letI := ShitaShach.instShamash
      (evalAfterDairyVerdict sc).floorRuling = .assur .derabanan) ∧
    (letI := ShitaRemaStandard.instWaitSix; letI := ShitaRemaStandard.instOneHour
     letI := ShitaRemaStandard.instHardCheese; letI := ShitaRemaStandard.instShamash
      (evalAfterDairyVerdict sc).floorRuling = .mutar) ∧
    (evalAfterDairyReceipt "YD 89:3 Shamash Server" sc).isKuliAlma = false := by
  decide

/-- **Certified Trace-Equivalence (`deriveAfterMeatStepTree`):**
Evaluating `deriveAfterMeatStepTree sc` under ANY valuation `v` agrees identically on `verdict`
with `evalAfterMeatVerdict sc`! -/
theorem deriveAfterMeatStepTree_eval_verdict (sc : AfterMeatScenario) (v : String → Bool) :
    ((deriveAfterMeatStepTree sc).eval v).verdict =
      (letI : WaitSixHoursAfterMeatRule := ⟨v disputeWaitSixHours.id⟩
       letI : OneHourMinhagVsTosafosRule := ⟨v disputeOneHourVsTosafos.id⟩
       letI : TavshilShelBasarRequiresWaitRule := ⟨v disputeTavshilShelBasar.id⟩
       evalAfterMeatVerdict sc) := by
  cases hpm : sc.priorMeat <;>
    simp only [deriveAfterMeatStepTree, deriveAfterMeatWaitStepTree, hpm]
  · simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem, hpm]
  · cases ht : sc.meatBetweenTeethRemaining <;> cases hr : sc.removedMeatFromTeeth <;>
      cases hrin : sc.rinsedAfterRemovingTeethMeat <;>
      cases h6 : v disputeWaitSixHours.id <;> cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
            Seif01.seif_89_1_afterMeat, Bind.bind, Pure.pure, hpm, ht, hr, hrin, h6, h1]
  · cases ht : sc.meatBetweenTeethRemaining <;> cases hr : sc.removedMeatFromTeeth <;>
      cases hrin : sc.rinsedAfterRemovingTeethMeat <;>
      cases h6 : v disputeWaitSixHours.id <;> cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
            Seif01.seif_89_1_afterMeat, Bind.bind, Pure.pure, hpm, ht, hr, hrin, h6, h1]
  · cases ht : sc.meatBetweenTeethRemaining <;> cases hr : sc.removedMeatFromTeeth <;>
      cases hrin : sc.rinsedAfterRemovingTeethMeat <;>
      cases h6 : v disputeWaitSixHours.id <;> cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
            Seif01.seif_89_1_afterMeat, Bind.bind, Pure.pure, hpm, ht, hr, hrin, h6, h1]
  · cases ht : sc.meatBetweenTeethRemaining <;> cases hr : sc.removedMeatFromTeeth <;>
      cases hrin : sc.rinsedAfterRemovingTeethMeat <;>
      cases h6 : v disputeWaitSixHours.id <;> cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
            Seif01.seif_89_1_afterMeat, Bind.bind, Pure.pure, hpm, ht, hr, hrin, h6, h1]
  · cases htav : v disputeTavshilShelBasar.id <;>
      cases ht : sc.meatBetweenTeethRemaining <;> cases hr : sc.removedMeatFromTeeth <;>
      cases hrin : sc.rinsedAfterRemovingTeethMeat <;>
      cases h6 : v disputeWaitSixHours.id <;> cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem,
            Seif01.seif_89_1_afterMeat, Bind.bind, Pure.pure, hpm, htav, ht, hr, hrin, h6, h1]
  · simp [mkSiman89Step, evalAfterMeatVerdict, evalAfterMeatOutcome, Seif03.seif_89_3_afterMeatItem, hpm]

/-- **Certified Trace-Equivalence (`deriveAfterDairyStepTree`):** -/
theorem deriveAfterDairyStepTree_eval_verdict (sc : AfterDairyScenario) (v : String → Bool) :
    ((deriveAfterDairyStepTree sc).eval v).verdict =
      (letI : WaitSixHoursAfterMeatRule := ⟨v disputeWaitSixHours.id⟩
       letI : OneHourMinhagVsTosafosRule := ⟨v disputeOneHourVsTosafos.id⟩
       letI : HardCheeseRequiresWaitRule := ⟨v disputeHardCheeseWait.id⟩
       letI : ShamashRequiresHandwashRule := ⟨v disputeShamashHandwash.id⟩
       evalAfterDairyVerdict sc) := by
  cases hsh : sc.isServerShamashOnly
  · cases hpd : sc.priorDairy <;>
      cases hh : v disputeHardCheeseWait.id <;>
      cases h6 : v disputeWaitSixHours.id <;>
      cases h1 : v disputeOneHourVsTosafos.id <;>
      simp [deriveAfterDairyStepTree, mkSiman89Step, evalAfterDairyVerdict, evalAfterDairyOutcome,
            Seif02.seif_89_2_afterDairy, Seif03.seif_89_3_afterDairyTavshilOrShamash,
            Seif01.waitWindowSatisfied, Bind.bind, Pure.pure, hsh, hpd, hh, h6, h1]
  · cases htouch : sc.touchedByHand <;> cases hhand : sc.hands <;>
      cases hsw : v disputeShamashHandwash.id <;>
      simp [deriveAfterDairyStepTree, mkSiman89Step, evalAfterDairyVerdict, evalAfterDairyOutcome,
            Seif03.seif_89_3_afterDairyTavshilOrShamash, Bind.bind, Pure.pure, hsh, htouch, hhand, hsw]

/-- **Certified Trace-Equivalence (`deriveSurfaceOrKnifeStepTree`):** -/
theorem deriveSurfaceOrKnifeStepTree_eval_verdict (q : SurfaceOrKnifeQuery) (v : String → Bool) :
    ((deriveSurfaceOrKnifeStepTree q).eval v).verdict =
      (letI : KnifeNeitzahPermitsInPracticeRule := ⟨v disputeKnifeNeitzah.id⟩
       evalSurfaceOrKnifeVerdict q) := by
  cases q with
  | leftoverDairyBreadOnTableBeforeMeat c =>
    simp [deriveSurfaceOrKnifeStepTree, mkSiman89Step, evalSurfaceOrKnifeVerdict,
          evalSurfaceOrKnifeOutcome, Seif04.seif_89_4_tableclothAndKnife]
  | eatOppositeOnUsedTablecloth c =>
    simp [deriveSurfaceOrKnifeStepTree, mkSiman89Step, evalSurfaceOrKnifeVerdict,
          evalSurfaceOrKnifeOutcome, Seif04.seif_89_4_tableclothAndKnife]
  | cutColdOppositeFoodWithUsedKnife s =>
    cases s <;> cases hk : v disputeKnifeNeitzah.id <;>
      simp [deriveSurfaceOrKnifeStepTree, mkSiman89Step, evalSurfaceOrKnifeVerdict,
            evalSurfaceOrKnifeOutcome, Seif04.seif_89_4_tableclothAndKnife, Bind.bind, Pure.pure, hk]
  | cutBreadForDairyWithMeatKnife s =>
    cases s <;> cases hk : v disputeKnifeNeitzah.id <;>
      simp [deriveSurfaceOrKnifeStepTree, mkSiman89Step, evalSurfaceOrKnifeVerdict,
            evalSurfaceOrKnifeOutcome, Seif04.seif_89_4_tableclothAndKnife, Bind.bind, Pure.pure, hk]

end HalachaLib.YorehDeah.Siman89
