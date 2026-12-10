import HalachaLib.YorehDeah.Siman66
import HalachaLib.YorehDeah.Siman79
import HalachaLib.YorehDeah.Siman81

/-!
# `HalachaLib.Pipelines.BaselineKashrus` — Cross-Siman Baseline Kashrus Pipeline (SA YD 66, 79, 81)

Thin cross-Siman composition layer combining three strict 1-Siman-per-file 3-tier modules:
- `HalachaLib.YorehDeah.Siman66` (*Hilchos Dam*, SA YD 66:1, 9–10)
- `HalachaLib.YorehDeah.Siman79` (Non-Kosher & Human Flesh, SA YD 79:1 / Rambam MA 2:3)
- `HalachaLib.YorehDeah.Siman81` (Milk Provenance, SA YD 81:1, 5, 7)

Provides unified meat/milk baseline evaluators, constructive proof-carrying derivers,
`CertifiedStep` producers, and all cross-Siman baseline soundness and safety theorems.
-/

namespace HalachaLib.Pipelines.BaselineKashrus

open HalachaLib

/-! ## 1. Direct Siman Re-Exports -/

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`? -/
abbrev hasTorahBloodProhibition := YorehDeah.Siman66.hasTorahBloodProhibition

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish (*Mar'is Ayin*). -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  YorehDeah.Siman66.evalSiman66FishBloodInDish hasScalesHeker

/-! ## 2. Cross-Siman Meat & Milk Evaluators (SA YD 66 + 79 + 81) -/

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* & *Dam* on a `MeatPortion`
(composing SA YD 66 and SA YD 79). -/
inductive MeatBasicOutcome where
  | cookOrBenefitNotApplicable
  | blood (outcome : YorehDeah.Siman66.BloodEatingOutcome)
  | flesh (outcome : YorehDeah.Siman79.FleshEatingOutcome)
  deriving DecidableEq, Repr

/-- Pure baseline *Ma'achalos Asuros* & *Dam* outcome on a `MeatPortion` (Rule A exhaustive). -/
def evalMeatBasicKashrusOutcome (m : MeatPortion) (act : MixtureAction) : MeatBasicOutcome :=
  match act with
  | .cook _ | .benefit _ => .cookOrBenefitNotApplicable
  | .eat _ =>
    match m.part with
    | .blood => .blood (YorehDeah.Siman66.evalBloodEating m.kind)
    | .flesh | .shalilFetus | .nonFleshStructural
    | .eggFinished | .eggUnfinishedYolkOnly | .eggUnlaid _ =>
      .flesh (YorehDeah.Siman79.evalFleshEating m.kind m.status)

/-- Attach canonical citations to a pure `MeatBasicOutcome`. -/
def MeatBasicOutcome.toScopedVerdict : MeatBasicOutcome → ScopedVerdict
  | .cookOrBenefitNotApplicable =>
    .notApplicable .maachalosAsuros YorehDeah.Siman79.anchorYD79CookOrBenefit.toCitation
  | .blood o => o.toScopedVerdict
  | .flesh o => o.toScopedVerdict

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone (SA YD 66 + 79). -/
def evalMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) : ScopedVerdict :=
  (evalMeatBasicKashrusOutcome m act).toScopedVerdict

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81). -/
abbrev MilkBasicOutcome := YorehDeah.Siman81.MilkBasicOutcome

/-- Pure baseline *Ma'achalos Asuros* outcome on a `MilkSubstance` (SA YD 81). -/
abbrev evalMilkBasicKashrusOutcome := YorehDeah.Siman81.evalMilkBasicKashrusOutcome

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone (SA YD 81). -/
abbrev evalMilkBasicKashrus := YorehDeah.Siman81.evalMilkBasicKashrus

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture` (SA YD 66, 79, 81). -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act, evalMilkBasicKashrus mix.liquid act]

/-! ## 3. Constructive Cross-Siman Derivations & `CertifiedStep` Pipeline -/

/-- Constructive `Type`-valued derivation of baseline *Ma'achalos Asuros* & *Dam* for a
`MeatPortion`, delegating blood eating to `Siman66.BloodEatingDeriv` and non-blood flesh
eating to `Siman79.FleshEatingDeriv`. -/
inductive MeatBasicKashrusDeriv (m : MeatPortion) (act : MixtureAction) : ScopedVerdict → Type where
  | non_eating_action
      (h : match act with | .cook _ | .benefit _ => True | .eat _ => False) :
      MeatBasicKashrusDeriv m act
        (.notApplicable .maachalosAsuros YorehDeah.Siman79.anchorYD79CookOrBenefit.toCitation)
  | blood_siman66
      (st : MixtureState) (h_act : act = .eat st) (h_part : m.part = .blood)
      {v : ScopedVerdict} (d : YorehDeah.Siman66.BloodEatingDeriv m.kind v) :
      MeatBasicKashrusDeriv m act v
  | flesh_siman79
      (st : MixtureState) (h_act : act = .eat st) (h_not_blood : m.part ≠ .blood)
      {v : ScopedVerdict} (d : YorehDeah.Siman79.FleshEatingDeriv m.kind m.status v) :
      MeatBasicKashrusDeriv m act v

def MeatBasicKashrusDeriv.findings {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → List IssurFinding
  | .non_eating_action _   => []
  | .blood_siman66 _ _ _ d => d.findings
  | .flesh_siman79 _ _ _ d => d.findings

def MeatBasicKashrusDeriv.toDerivationNode {m : MeatPortion} {act : MixtureAction} {v : ScopedVerdict} :
    MeatBasicKashrusDeriv m act v → DerivationNode
  | .non_eating_action _ =>
    .node "BasicKashrus.meat.non_eating_action"
      "Baseline Ma'achalos Asuros & Dam do not apply to cooking or hana'ah -> Not Applicable"
      YorehDeah.Siman79.anchorYD79CookOrBenefit
      [("meat", m.pretty), ("action", act.pretty)] [] []
  | .blood_siman66 _ _ _ d => d.toDerivationNode act.pretty
  | .flesh_siman79 _ _ _ d => d.toDerivationNode m.pretty act.pretty

/-- Constructive `Type`-valued derivation for a `MilkSubstance` (delegating to `Siman81`). -/
abbrev MilkBasicKashrusDeriv := YorehDeah.Siman81.MilkBasicKashrusDeriv

/-- Exhaustive constructive deriver for `MeatPortion` baseline kashrus (Rule A exhaustive, zero wildcards). -/
def deriveMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) :
    Σ v : ScopedVerdict, MeatBasicKashrusDeriv m act v :=
  match act with
  | .cook _ => ⟨_, .non_eating_action trivial⟩
  | .benefit _ => ⟨_, .non_eating_action trivial⟩
  | .eat st =>
    match m with
    | ⟨kind, .blood, _⟩ =>
      ⟨_, .blood_siman66 st rfl rfl (YorehDeah.Siman66.deriveBloodEating kind).2⟩
    | ⟨kind, .flesh, sh⟩ | ⟨kind, .shalilFetus, sh⟩ | ⟨kind, .nonFleshStructural, sh⟩
    | ⟨kind, .eggFinished, sh⟩ | ⟨kind, .eggUnfinishedYolkOnly, sh⟩ | ⟨kind, .eggUnlaid _, sh⟩ =>
      ⟨_, .flesh_siman79 st rfl (fun h => by cases h) (YorehDeah.Siman79.deriveFleshEating kind sh).2⟩

/-- Exhaustive constructive deriver for `MilkSubstance` baseline kashrus (SA YD 81). -/
abbrev deriveMilkBasicKashrus := YorehDeah.Siman81.deriveMilkBasicKashrus

/-- Convert a `FoodMixture` baseline kashrus check into proof-carrying `CertifiedStep`s. -/
def deriveBasicKashrusSteps (mix : FoodMixture) (act : MixtureAction) : List CertifiedStep :=
  let dm := deriveMeatBasicKashrus mix.meat act
  let dl := deriveMilkBasicKashrus mix.liquid act
  [ { verdict := dm.1, findings := dm.2.findings, derivation := dm.2.toDerivationNode }
  , { verdict := dl.1, findings := dl.2.findings, derivation := dl.2.toDerivationNode } ]

/-! ## 4. Preserved Cross-Siman Soundness, Severity & Safety Theorems -/

attribute [simp]
  evalMeatBasicKashrusOutcome MeatBasicOutcome.toScopedVerdict

/-- **Adversarial Safety Invariant:** Eating ANY human anatomical part (flesh,
blood, unlaid egg, etc.) NEVER evaluates to `.mutar` under `evalMeatBasicKashrus`. -/
theorem human_flesh_and_blood_never_mutar_to_eat
    (part : AnimalPart) (sh : ShechitaStatus) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.human, part, sh⟩ (.eat st)).floorRuling ≠ .mutar := by
  cases part <;> simp [evalMeatBasicKashrus, ScopedVerdict.floorRuling]

/-- **Adversarial Safety Invariant:** Eating ANY part of a non-kosher animal
(`behemahTemeah`) ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_never_mutar_to_eat
    (part : AnimalPart) (sh : ShechitaStatus) (st : MixtureState) :
    (evalMeatBasicKashrus ⟨.behemahTemeah, part, sh⟩ (.eat st)).floorRuling = .assur .doraisa := by
  cases part <;> rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (evalSiman66FishBloodInDish false).floorRuling = .assur .derabanan ∧
    (evalSiman66FishBloodInDish true).floorRuling = .mutar :=
  YorehDeah.Siman66.fish_blood_scales_heker_resolves_maris_ayin

/-- **Exact Soundness Theorem:** `deriveMeatBasicKashrus` agrees identically with `evalMeatBasicKashrus`. -/
theorem deriveMeatBasicKashrus_eq_eval (m : MeatPortion) (act : MixtureAction) :
    (deriveMeatBasicKashrus m act).1 = evalMeatBasicKashrus m act := by
  rcases m with ⟨kind, part, sh⟩
  cases act with
  | cook _ => rfl
  | benefit _ => rfl
  | eat _ =>
    cases part <;> cases kind <;> cases sh <;> rfl

/-- **Exact Soundness Theorem:** `deriveMilkBasicKashrus` agrees identically with `evalMilkBasicKashrus`. -/
theorem deriveMilkBasicKashrus_eq_eval (liq : MilkSubstance) (act : MixtureAction) :
    (deriveMilkBasicKashrus liq act).1 = evalMilkBasicKashrus liq act :=
  YorehDeah.Siman81.deriveMilkBasicKashrus_eq_eval liq act

/-- **Fine-Grained Severity Theorem (*Dam* = *Kares*):** Eating blood of a kosher cow
produces an `IssurFinding` at the `.doraisa .kares` rung (strictly stricter than a *Lav*). -/
theorem deriveMeatBasicKashrus_dam_is_kares (s : KosherLivestock) (sh : ShechitaStatus) (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.behemahTehorah s, .blood, sh⟩ (.eat st)).2.findings =
      [⟨.dam, .doraisa .kares, YorehDeah.Siman66.anchorYD66TorahDam⟩] := rfl

/-- **Fine-Grained Severity Theorem (Human Flesh = *Issur Aseh*):** Eating human flesh
records the Rambam `.doraisa .issurAseh` rung. -/
theorem deriveMeatBasicKashrus_human_is_issurAseh (sh : ShechitaStatus) (st : MixtureState) :
    (deriveMeatBasicKashrus ⟨.human, .flesh, sh⟩ (.eat st)).2.findings =
      [⟨.maachalosAsuros, .doraisa .issurAseh, YorehDeah.Siman79.anchorYD79HumanFlesh⟩] := rfl

end HalachaLib.Pipelines.BaselineKashrus
