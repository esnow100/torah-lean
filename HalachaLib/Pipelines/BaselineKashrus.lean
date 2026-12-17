import HalachaLib.YorehDeah.Siman66
import HalachaLib.YorehDeah.Siman79
import HalachaLib.YorehDeah.Siman81

/-!
# `HalachaLib.Pipelines.BaselineKashrus` — Cross-Siman Baseline Kashrus Pipeline (SA & Rema YD 66, 79, 81)

Thin cross-Siman composition layer combining three strict 1-Siman-per-file 3-tier modules:
- `HalachaLib.YorehDeah.Siman66` (*Hilchos Dam*, SA & Rema YD 66:1, 9–10)
- `HalachaLib.YorehDeah.Siman79` (Non-Kosher, *Neveilah*, *Treifah* & Human Flesh, SA & Rema YD 79:1 / Rambam MA 2:3)
- `HalachaLib.YorehDeah.Siman81` (Mammal-Only Milk Provenance, SA YD 81:1, 5, 7)

Provides unified meat/milk baseline evaluators (passing `isInMixture := true` to Rema YD 66:10 inside
`evalBasicKashrus` / `deriveBasicKashrusSteps`), constructive proof-carrying derivers,
`CertifiedStep` & 4-part `PsakReceipt` producers, and cross-Siman soundness and safety theorems.
-/

namespace HalachaLib.Pipelines.BaselineKashrus

open HalachaLib

/-! ## 1. Direct Siman Re-Exports -/

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `MeatPortion`? -/
abbrev hasTorahBloodProhibition := YorehDeah.Siman66.hasTorahBloodProhibition

/-- SA & Rema YD 66:10 human blood rule (standalone vs. in a mixture). -/
abbrev seif_66_10_humanBlood := YorehDeah.Siman66.seif_66_10_humanBlood

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish (*Mar'is Ayin*). -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  YorehDeah.Siman66.evalSiman66FishBloodInDish hasScalesHeker

/-! ## 2. Cross-Siman Meat & Milk Evaluators (SA & Rema YD 66 + 79 + 81) -/

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* & *Dam* on a `MeatPortion`
(composing SA & Rema YD 66 and SA & Rema YD 79). -/
inductive MeatBasicOutcome where
  | cookOrBenefitNotApplicable
  | blood (outcome : YorehDeah.Siman66.BloodEatingOutcome)
  | flesh (outcome : YorehDeah.Siman79.FleshEatingOutcome)
  deriving DecidableEq, Repr

/-- Pure baseline *Ma'achalos Asuros* & *Dam* outcome on a `MeatPortion` (Rule A exhaustive, zero wildcards).
Delegates blood parts (`Siman66.isBloodPortion m = true`) to `Siman66.evalBloodEating` and non-blood parts
to `Siman79.evalFleshEating`.
`isInMixture = true` applies Rema YD 66:10 (*אינו אוסר תערובתו*) for human blood inside a food/liquid mixture;
`isInMixture = false` (default) applies SA YD 66:10 (*Mar'is Ayin*, *D'Rabbanan*) for standalone separated human blood. -/
def evalMeatBasicKashrusOutcome
    (m : MeatPortion)
    (act : MixtureAction)
    (isInMixture : Bool := false) : MeatBasicOutcome :=
  match act with
  | .cook .fire | .cook .smoked | .cook .hotSprings
  | .benefit .cold | .benefit (.cooked .fire) | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) =>
    .cookOrBenefitNotApplicable
  | .eat .cold | .eat (.cooked .fire) | .eat (.cooked .smoked) | .eat (.cooked .hotSprings) =>
    match YorehDeah.Siman66.isBloodPortion m with
    | true  => .blood (YorehDeah.Siman66.evalBloodEating m isInMixture)
    | false => .flesh (YorehDeah.Siman79.evalFleshEating m)

/-- Attach canonical citations to a pure `MeatBasicOutcome`. -/
def MeatBasicOutcome.toScopedVerdict : MeatBasicOutcome → ScopedVerdict
  | .cookOrBenefitNotApplicable =>
    .notApplicable .maachalosAsuros YorehDeah.Siman79.anchorYD79CookOrBenefit.toCitation
  | .blood o => o.toScopedVerdict
  | .flesh o => o.toScopedVerdict

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone (SA & Rema YD 66 + 79). -/
def evalMeatBasicKashrus
    (m : MeatPortion)
    (act : MixtureAction)
    (isInMixture : Bool := false) : ScopedVerdict :=
  (evalMeatBasicKashrusOutcome m act isInMixture).toScopedVerdict

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81). -/
abbrev MilkBasicOutcome := YorehDeah.Siman81.MilkBasicOutcome

/-- Pure baseline *Ma'achalos Asuros* outcome on a `MilkSubstance` (SA YD 81). -/
abbrev evalMilkBasicKashrusOutcome := YorehDeah.Siman81.evalMilkBasicKashrusOutcome

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone (SA YD 81). -/
abbrev evalMilkBasicKashrus := YorehDeah.Siman81.evalMilkBasicKashrus

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture` (SA & Rema YD 66, 79, 81).
Passes `isInMixture := true` to `evalMeatBasicKashrus` because `FoodMixture` models a meat+liquid mixture
where Rema YD 66:10 explicitly rules human blood *אינו אוסר תערובתו*. -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act true, evalMilkBasicKashrus mix.liquid act]

/-! ## 3. Constructive Cross-Siman Derivations, `CertifiedStep`s & 4-Part `PsakReceipt` -/

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* & *Dam* for a
`MeatPortion`, delegating blood eating to `Siman66.BloodEatingDeriv` and non-blood flesh
eating to `Siman79.FleshEatingDeriv`. -/
inductive MeatBasicKashrusDeriv (m : MeatPortion) (act : MixtureAction) (isInMixture : Bool) :
    ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MeatBasicKashrusDeriv m act isInMixture
        (.notApplicable .maachalosAsuros YorehDeah.Siman79.anchorYD79CookOrBenefit.toCitation)
  | blood_siman66
      (st : MixtureState) (h_act : act = .eat st)
      (h_blood : YorehDeah.Siman66.isBloodPortion m = true)
      {v : ScopedVerdict} (d : YorehDeah.Siman66.BloodEatingDeriv m isInMixture v) :
      MeatBasicKashrusDeriv m act isInMixture v
  | flesh_siman79
      (st : MixtureState) (h_act : act = .eat st)
      (h_not_blood : YorehDeah.Siman66.isBloodPortion m = false)
      {v : ScopedVerdict} (d : YorehDeah.Siman79.FleshEatingDeriv m v) :
      MeatBasicKashrusDeriv m act isInMixture v

def MeatBasicKashrusDeriv.findings
    {m : MeatPortion} {act : MixtureAction} {isInMixture : Bool} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act isInMixture v → List IssurFinding
  | .non_eating_action _   => []
  | .blood_siman66 _ _ _ d => d.findings
  | .flesh_siman79 _ _ _ d => d.findings

def MeatBasicKashrusDeriv.toDerivationNode
    {m : MeatPortion} {act : MixtureAction} {isInMixture : Bool} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act isInMixture v → DerivationNode
  | .non_eating_action _ =>
    .node "BasicKashrus.meat.non_eating_action"
      "Baseline Ma'achalos Asuros & Dam do not apply to cooking or hana'ah -> Not Applicable"
      YorehDeah.Siman79.anchorYD79CookOrBenefit
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .blood_siman66 _ _ _ d => d.toDerivationNode act.pretty
  | .flesh_siman79 _ _ _ d => d.toDerivationNode act.pretty

/-- Constructive `Type`-valued derivation for a `MilkSubstance` (delegating to `Siman81`). -/
abbrev MilkBasicKashrusDeriv := YorehDeah.Siman81.MilkBasicKashrusDeriv

/-- Exhaustive constructive deriver for `MeatPortion` baseline kashrus (Rule A exhaustive, zero wildcards). -/
def deriveMeatBasicKashrus
    (m : MeatPortion)
    (act : MixtureAction)
    (isInMixture : Bool := false) :
    Σ v : ScopedVerdict, MeatBasicKashrusDeriv m act isInMixture v :=
  match act with
  | .cook .fire | .cook .smoked | .cook .hotSprings => ⟨_, .non_eating_action trivial⟩
  | .benefit .cold | .benefit (.cooked .fire) | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) =>
    ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match h_blood : YorehDeah.Siman66.isBloodPortion m with
    | true =>
      ⟨_, .blood_siman66 st rfl h_blood (YorehDeah.Siman66.deriveBloodEating m isInMixture).2⟩
    | false =>
      ⟨_, .flesh_siman79 st rfl h_blood (YorehDeah.Siman79.deriveFleshEating m).2⟩

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (SA YD 81). -/
abbrev deriveMilkBasicKashrus := YorehDeah.Siman81.deriveMilkBasicKashrus

/-- Convert a `FoodMixture` baseline kashrus check into proof-carrying `CertifiedStep`s
(passing `isInMixture := true` for the meat/blood component per Rema YD 66:10). -/
def deriveBasicKashrusSteps (mix : FoodMixture) (act : MixtureAction) : List CertifiedStep :=
  let dm := deriveMeatBasicKashrus mix.meat act true
  let dl := deriveMilkBasicKashrus mix.liquid act
  [ { verdict := dm.1, findings := dm.2.findings, derivation := dm.2.toDerivationNode }
  , { verdict := dl.1, findings := dl.2.findings, derivation := dl.2.toDerivationNode } ]

def baselineKashrusCheckedDomains : List String :=
  [ "Hilchos Dam (SA & Rema YD 66:1, 9–10)"
  , "Baseline Ma'achalos Asuros — Species, Neveilah, Treifah & Human Flesh (SA & Rema YD 79:1 / Devarim 14:21 / Shemos 22:30)"
  , "Milk Provenance — Non-Kosher, Treifah/Neveilah & Expressed Human Milk (SA YD 81:1, 5, 7)" ]

def baselineKashrusUncheckedDomains : List String :=
  [ "Hilchos Basar B'Chalav (SA YD 87–97 — composed separately in Siman87)"
  , "Melichah / Salting & Blood Extraction (SA YD 69–78)"
  , "Cheilev & Gid HaNasheh (SA YD 64–65)"
  , "Chalav Akum / Bishul Akum / Sechorah B'Devarim Asurim (SA YD 113–117)" ]

def baselineKashrusAssumedMetzius : List String :=
  [ "Species, anatomical part, and ShechitaStatus accurately reflect the physical item"
  , "Human milk is expressed into a vessel/hand (SA YD 81:7), not direct adult nursing"
  , "FoodMixture represents a combined mixture context for Rema YD 66:10 (אינו אוסר תערובתו)" ]

/-- **4-Part `PsakReceipt` Entrypoint** for standalone Baseline Kashrus (SA & Rema YD 66, 79, 81). -/
def evalBasicKashrusReceipt (title : String) (mix : FoodMixture) (act : MixtureAction) : PsakReceipt :=
  composeCompoundReceipt
    title
    (mix.toScenarioFacts act)
    ((deriveBasicKashrusSteps mix act).map DisputeTree.leaf)
    baselineKashrusCheckedDomains
    baselineKashrusUncheckedDomains
    baselineKashrusAssumedMetzius

/-! ## 4. Preserved Cross-Siman Soundness, Severity & Safety Theorems -/

attribute [simp]
  evalMeatBasicKashrusOutcome MeatBasicOutcome.toScopedVerdict

/-- **Adversarial Safety Invariant (Rema YD 79:1):** Eating human flesh ALWAYS
evaluates to `.assur .doraisa` under `evalMeatBasicKashrus` (standalone or mixed). -/
theorem human_flesh_never_mutar_to_eat
    (st : MixtureState) (isInMix : Bool) :
    (evalMeatBasicKashrus (.human .flesh) (.eat st) isInMix).floorRuling = .assur .doraisa := by
  cases st with
  | cold => rfl
  | cooked m => cases m <;> rfl

/-- **SA & Rema YD 66:10 Invariant (Human Blood):**
Separated standalone human blood (`isInMixture = false`) is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*, SA 66:10),
whereas human blood mixed into food/liquid (`isInMixture = true`) does NOT forbid its mixture
(*אינו אוסר תערובתו*, Rema 66:10)! -/
theorem human_blood_standalone_assur_and_mixture_mutar
    (st : MixtureState) :
    (evalMeatBasicKashrus (.human .blood) (.eat st) false).floorRuling = .assur .derabanan ∧
    (evalMeatBasicKashrus (.human .blood) (.eat st) true).floorRuling = .mutar := by
  cases st with
  | cold => exact ⟨rfl, rfl⟩
  | cooked m => cases m <;> exact ⟨rfl, rfl⟩

/-- **`evalBasicKashrus` Mixture-Context Invariant (Rema YD 66:10):**
Evaluating a `FoodMixture` containing human blood in kosher cow milk passes `isInMixture := true`
to `Siman66`, so the combined baseline kashrus ruling is `.mutar` (*אינו אוסר תערובתו*). -/
theorem human_blood_in_kosher_milk_mixture_permitted
    (s : KosherLivestock) (isMom heker : Bool) (ctx : RulingContext) (st : MixtureState) :
    (combineVerdicts
      (evalBasicKashrus ⟨.human .blood, .liveAnimalMilk (.behemahTehorah s .kosher) isMom, heker, ctx⟩ (.eat st))).ruling =
      .mutar := by
  cases s <;> cases isMom <;> cases st with
  | cold => rfl
  | cooked m => cases m <;> rfl

/-- **Adversarial Safety Invariant (SA YD 79:1 & 66:1):** Eating ANY part of a non-kosher mammal
(`behemahTemeah`) ALWAYS evaluates to `.assur .doraisa` (standalone or mixed). -/
theorem behemahTemeah_never_mutar_to_eat
    (part : MammalPart) (st : MixtureState) (isInMix : Bool) :
    (evalMeatBasicKashrus (.behemahTemeah part) (.eat st) isInMix).floorRuling = .assur .doraisa := by
  cases part <;> cases st with
  | cold => rfl
  | cooked m => cases m <;> rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar :=
  YorehDeah.Siman66.fish_blood_scales_heker_resolves_maris_ayin

/-- **Exact Soundness Theorem:** `deriveMeatBasicKashrus` agrees identically with `evalMeatBasicKashrus`. -/
theorem deriveMeatBasicKashrus_eq_eval (m : MeatPortion) (act : MixtureAction) (isInMixture : Bool) :
    (deriveMeatBasicKashrus m act isInMixture).1 = evalMeatBasicKashrus m act isInMixture := by
  cases act with
  | cook cm => cases cm <;> rfl
  | benefit st =>
    cases st with
    | cold => rfl
    | cooked cm => cases cm <;> rfl
  | eat st =>
    cases st with
    | cold =>
      simp only [deriveMeatBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome]
      split
      next h =>
        simp only [h, MeatBasicOutcome.toScopedVerdict,
                   YorehDeah.Siman66.deriveBloodEating_eq_eval, YorehDeah.Siman66.evalBloodEatingVerdict]
      next h =>
        simp only [h, MeatBasicOutcome.toScopedVerdict,
                   YorehDeah.Siman79.deriveFleshEating_eq_eval, YorehDeah.Siman79.evalFleshEatingVerdict]
    | cooked cm =>
      cases cm <;>
        (simp only [deriveMeatBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome];
         split
         next h =>
           simp only [h, MeatBasicOutcome.toScopedVerdict,
                      YorehDeah.Siman66.deriveBloodEating_eq_eval, YorehDeah.Siman66.evalBloodEatingVerdict]
         next h =>
           simp only [h, MeatBasicOutcome.toScopedVerdict,
                      YorehDeah.Siman79.deriveFleshEating_eq_eval, YorehDeah.Siman79.evalFleshEatingVerdict])

/-- **Exact Soundness Theorem:** `deriveMilkBasicKashrus` agrees identically with `evalMilkBasicKashrus`. -/
theorem deriveMilkBasicKashrus_eq_eval (liq : MilkSubstance) (act : MixtureAction) :
    (deriveMilkBasicKashrus liq act).1 = evalMilkBasicKashrus liq act :=
  YorehDeah.Siman81.deriveMilkBasicKashrus_eq_eval liq act

/-- **Exact Pipeline Soundness Theorem:** `deriveBasicKashrusSteps` verdicts match `evalBasicKashrus` identically. -/
theorem deriveBasicKashrusSteps_verdicts_eq_eval (mix : FoodMixture) (act : MixtureAction) :
    (deriveBasicKashrusSteps mix act).map (·.verdict) = evalBasicKashrus mix act := by
  simp [deriveBasicKashrusSteps, evalBasicKashrus,
        deriveMeatBasicKashrus_eq_eval, deriveMilkBasicKashrus_eq_eval]

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Eating blood of a kosher cow
produces an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveMeatBasicKashrus_dam_is_kares
    (s : KosherLivestock) (sh : ShechitaStatus) (st : MixtureState) (isInMix : Bool) :
    (deriveMeatBasicKashrus (.behemahTehorah s .blood sh) (.eat st) isInMix).2.findings =
      [⟨.dam, .doraisa .kares, YorehDeah.Siman66.anchorYD66TorahDam⟩] := by
  cases s <;> cases sh <;> rfl

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam / Rema `.doraisa .issurAseh` rung. -/
theorem deriveMeatBasicKashrus_human_is_issurAseh (st : MixtureState) (isInMix : Bool) :
    (deriveMeatBasicKashrus (.human .flesh) (.eat st) isInMix).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, YorehDeah.Siman79.anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.Pipelines.BaselineKashrus
