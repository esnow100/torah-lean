import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.BasicKashrus

/-!
# `HalachaLib.Text.BasicKashrus` — Primary-Source Anchors & Citation Adapters (SA YD 66, 79, 81)

All human-readable citation cards (`SourceAnchor`) and thin `ScopedVerdict` adapters for baseline
*Ma'achalos Asuros* & *Dam* (SA YD 66:1, 9–10; 79:1; 81:1, 5, 7). Strictly separated from
`Spec/BasicKashrus.lean` and `Proofs/BasicKashrus.lean` for fast text-drift auditing.
-/

namespace HalachaLib.Issurim

open HalachaLib

/-! ## 1. Canonical `SourceAnchor`s (SA YD 66, 79, 81) -/

def anchorYD79CookOrBenefit : SourceAnchor :=
  { id := "SA.YD.79.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79 / 66 / 87:3"
    principle := "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah" }

def anchorYD66TorahDam : SourceAnchor :=
  { id := "SA.YD.66.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 17:10 / SA YD 66:1"
    principle := "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat" }

def anchorYD66HumanBlood : SourceAnchor :=
  { id := "SA.YD.66.10"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:10"
    principle := "Separated human blood is Assur D'Rabbanan due to Mar'is Ayin" }

def anchorYD66FishLocustBlood : SourceAnchor :=
  { id := "SA.YD.66.9"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 66:9"
    principle := "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin in a vessel)" }

def anchorYD79NonKosherFlesh : SourceAnchor :=
  { id := "SA.YD.79.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Vayikra 11 / SA YD 79"
    principle := "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat" }

def anchorYD79HumanFlesh : SourceAnchor :=
  { id := "RAMBAM.MA.2.3"
    corpus := .rambam
    division := "Ma'achalos Asuros"
    ref := "Rambam Ma'achalos Asuros 2:3 / SA YD 79:1"
    principle := "Consuming human flesh/parts is forbidden (Issur Aseh D'Oraisa per Rambam; D'Rabbanan per Ramban/Rashba — fail-safe Assur)" }

def anchorYD79KosherSpecies : SourceAnchor :=
  { id := "SA.YD.79.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 79"
    principle := "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition" }

def anchorYD81CookOrBenefit : SourceAnchor :=
  { id := "SA.YD.81.1.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:1 / 87:3"
    principle := "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros" }

def anchorYD81NonKosherMilk : SourceAnchor :=
  { id := "SA.YD.81.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Bechoros 5b / SA YD 81:1"
    principle := "Milk of a non-kosher animal is Assur D'Oraisa to consume" }

def anchorYD81KosherMilk : SourceAnchor :=
  { id := "SA.YD.81.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81"
    principle := "Milk from kosher species has no baseline Ma'achalos Asuros prohibition" }

def anchorYD81HumanMilk : SourceAnchor :=
  { id := "SA.YD.81.7"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:7"
    principle := "Expressed human milk has no baseline Ma'achalos Asuros prohibition (subject to YD 87:4 Mar'is Ayin with meat)" }

def anchorYD81NonAnimalLiquid : SourceAnchor :=
  { id := "SA.YD.81.other"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81"
    principle := "Liquid has no baseline Ma'achalos Asuros prohibition" }

/-! ## 2. Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical citations to a pure `MeatBasicOutcome`. -/
def MeatBasicOutcome.toScopedVerdict : MeatBasicOutcome → ScopedVerdict
  | .cookOrBenefitNotApplicable => .notApplicable .maachalosAsuros anchorYD79CookOrBenefit.toCitation
  | .torahDam tier              => .applies .dam tier anchorYD66TorahDam.toCitation
  | .humanBloodMarisAyin tier   => .applies .marisAyin tier anchorYD66HumanBlood.toCitation
  | .fishOrLocustBloodExcluded  => .notApplicable .dam anchorYD66FishLocustBlood.toCitation
  | .nonKosherFlesh tier        => .applies .maachalosAsuros tier anchorYD79NonKosherFlesh.toCitation
  | .humanFlesh tier            => .applies .maachalosAsuros tier anchorYD79HumanFlesh.toCitation
  | .kosherSpeciesExcluded      => .notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation

/-- Attach canonical citations to a pure `MilkBasicOutcome`. -/
def MilkBasicOutcome.toScopedVerdict : MilkBasicOutcome → ScopedVerdict
  | .cookOrBenefitNotApplicable => .notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation
  | .nonKosherMilk tier         => .applies .maachalosAsuros tier anchorYD81NonKosherMilk.toCitation
  | .kosherMilkExcluded         => .notApplicable .maachalosAsuros anchorYD81KosherMilk.toCitation
  | .humanMilkExcluded          => .notApplicable .maachalosAsuros anchorYD81HumanMilk.toCitation
  | .nonAnimalLiquidExcluded    => .notApplicable .maachalosAsuros anchorYD81NonAnimalLiquid.toCitation

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone. -/
def evalMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) : ScopedVerdict :=
  (evalMeatBasicKashrusOutcome m act).toScopedVerdict

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone. -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  (evalMilkBasicKashrusOutcome liq act).toScopedVerdict

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture`. -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act, evalMilkBasicKashrus mix.liquid act]

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish.
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  match Seif66_1_9_10.evalFishBloodInDishRuling hasScalesHeker with
  | .mutar =>
    .notApplicable .marisAyin
      ⟨"SA YD 66:9", "Visible fish scales serve as a valid Heker resolving Mar'is Ayin for fish blood"⟩
  | .assur tier =>
    .applies .marisAyin tier
      ⟨"SA YD 66:9", "Fish blood collected in a dish without scales is Assur D'Rabbanan due to Mar'is Ayin"⟩

end HalachaLib.Issurim
