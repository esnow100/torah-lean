import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.Spec.YorehDeah.Siman81

/-!
# `HalachaLib.Text.YorehDeah.Siman81` — Primary-Source Anchors & Citation Adapters (SA YD 81:1, 5, 7)

Canonical `SourceAnchor` cards and thin `ScopedVerdict` adapters for milk provenance
(*Ma'achalos Asuros*, SA YD 81:1, 5, 7). Strictly separated from `Spec/YorehDeah/Siman81.lean`
and `Proofs/YorehDeah/Siman81.lean` for fast text-drift auditing.
-/

namespace HalachaLib.YorehDeah.Siman81

open HalachaLib

/-! ## 1. Canonical `SourceAnchor`s (SA YD 81:1, 5, 7) -/

def Seif01.anchorCookOrBenefit : SourceAnchor :=
  { id := "SA.YD.81.1.cook_benefit"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:1 / 87:3"
    principle := "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros" }

def Seif01.anchorNonKosherMilk : SourceAnchor :=
  { id := "SA.YD.81.1"
    corpus := .shulchanAruch
    division := "YD"
    ref := "Bechoros 5b / SA YD 81:1"
    principle := "Milk of a non-kosher or treifah/neveilah mammal is Assur D'Oraisa to consume" }

def Seif05.anchorKosherMilk : SourceAnchor :=
  { id := "SA.YD.81.kosher"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:5"
    principle := "Milk from kosher mammal species has no baseline Ma'achalos Asuros prohibition" }

def Seif07.anchorHumanMilk : SourceAnchor :=
  { id := "SA.YD.81.7"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:7"
    principle := "Expressed human milk has no baseline Ma'achalos Asuros prohibition (subject to YD 87:4 Mar'is Ayin with meat)" }

def Seif05.anchorNonAnimalLiquid : SourceAnchor :=
  { id := "SA.YD.81.other"
    corpus := .shulchanAruch
    division := "YD"
    ref := "SA YD 81:5"
    principle := "Liquid has no baseline Ma'achalos Asuros prohibition" }

abbrev anchorYD81CookOrBenefit : SourceAnchor := Seif01.anchorCookOrBenefit
abbrev anchorYD81NonKosherMilk : SourceAnchor := Seif01.anchorNonKosherMilk
abbrev anchorYD81KosherMilk : SourceAnchor := Seif05.anchorKosherMilk
abbrev anchorYD81HumanMilk : SourceAnchor := Seif07.anchorHumanMilk
abbrev anchorYD81NonAnimalLiquid : SourceAnchor := Seif05.anchorNonAnimalLiquid

/-! ## 2. Citation-Bearing `ScopedVerdict` Adapters -/

/-- Attach canonical citations to a pure `MilkBasicOutcome`. -/
def MilkBasicOutcome.toScopedVerdict : MilkBasicOutcome → ScopedVerdict
  | .cookOrBenefitNotApplicable => .notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation
  | .nonKosherMilk tier         => .applies .maachalosAsuros tier anchorYD81NonKosherMilk.toCitation
  | .kosherMilkExcluded         => .notApplicable .maachalosAsuros anchorYD81KosherMilk.toCitation
  | .humanMilkExcluded          => .notApplicable .maachalosAsuros anchorYD81HumanMilk.toCitation
  | .nonAnimalLiquidExcluded    => .notApplicable .maachalosAsuros anchorYD81NonAnimalLiquid.toCitation

/-- Check baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81:1, 5, 7). -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  (evalMilkBasicKashrusOutcome liq act).toScopedVerdict

end HalachaLib.YorehDeah.Siman81
