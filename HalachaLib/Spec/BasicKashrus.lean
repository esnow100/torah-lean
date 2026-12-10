import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.BasicKashrus` — Baseline *Ma'achalos Asuros* & *Dam* Specification

Pure, human-auditable halachic specification for intrinsic dietary prohibitions
that are orthogonal to *Basar B'Chalav* (strictly zero proof tactics, zero imports
from `HalachaLib.Proofs.*`):
- **Non-kosher mammal flesh/parts (`behemahTemeah`)**: *Assur D'Oraisa* to eat
  (Vayikra 11 / SA YD 79), permitted in cooking and *hana'ah*.
- **Non-kosher mammal milk**: *Assur D'Oraisa* to eat (*ha'yotzei min ha'tamei
  tamei*, Bechoros 5b / SA YD 81:1), permitted in cooking and *hana'ah*.
- **Animal & poultry blood (`dam`)**: *Assur D'Oraisa* (Kares) to eat
  (Vayikra 17:10 / SA YD 66:1), permitted in cooking and *hana'ah*.
  Fish and locust blood (`dagTahor`, `chagavTahor`) are excluded from Torah *dam*
  (SA YD 66:9 — subject only to *Mar'is Ayin* when collected in a dish without scales).

Combining this module with `Siman87` via `combineVerdicts` guarantees that
single-topic exemptions (like SA YD 87:3 excluding pork from *Basar B'Chalav*)
can NEVER cause the system to rule that eating pork or blood in milk is `MUTAR`.
-/

namespace HalachaLib.Issurim

open HalachaLib

/-! ## Canonical `SourceAnchor`s (SA YD 66, 79, 81) -/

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

/-! ## Baseline Dietary Evaluators (Exhaustive, Zero Wildcards) -/

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`?
Applies to kosher/non-kosher mammals, wild game, and poultry; NOT fish or locusts. -/
def hasTorahBloodProhibition : AnimalKind → Bool
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor => true
  | .dagTahor | .chagavTahor | .human => false

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone.
Uses exhaustive pattern matching (no wildcard catch-alls on `AnimalKind` or
`AnimalPart`, including `eggUnlaid`) so adding any new species or part forces explicit review. -/
def evalMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros anchorYD79CookOrBenefit.toCitation
  | .eat _ =>
    match m.part with
    | .blood =>
      match m.kind with
      | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor =>
        .applies .dam .doraisa anchorYD66TorahDam.toCitation
      | .human =>
        .applies .marisAyin .derabanan anchorYD66HumanBlood.toCitation
      | .dagTahor | .chagavTahor =>
        .notApplicable .dam anchorYD66FishLocustBlood.toCitation
    | .flesh | .shalilFetus | .nonFleshStructural
    | .eggFinished | .eggUnfinishedYolkOnly | .eggUnlaid _ =>
      match m.kind with
      | .behemahTemeah =>
        .applies .maachalosAsuros .doraisa anchorYD79NonKosherFlesh.toCitation
      | .human =>
        .applies .maachalosAsuros .doraisa anchorYD79HumanFlesh.toCitation
      | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
        .notApplicable .maachalosAsuros anchorYD79KosherSpecies.toCitation

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone.
Matches exhaustively over every `MilkSubstance` and `AnimalKind`. -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros anchorYD81CookOrBenefit.toCitation
  | .eat _ =>
    match liq with
    | .liveAnimalMilk src _ | .deadAnimalMilk src | .maleAnimalMilk src =>
      match src with
      | .behemahTemeah =>
        .applies .maachalosAsuros .doraisa anchorYD81NonKosherMilk.toCitation
      | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor =>
        .notApplicable .maachalosAsuros anchorYD81KosherMilk.toCitation
      | .human =>
        .notApplicable .maachalosAsuros anchorYD81HumanMilk.toCitation
    | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
    | .stomachMilkKarush | .pareveSubstitute =>
      .notApplicable .maachalosAsuros anchorYD81NonAnimalLiquid.toCitation

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture`. -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act, evalMilkBasicKashrus mix.liquid act]

/-- Cross-Torah YD 66:9 showcase: Fish blood collected in a dish.
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3! -/
def evalSiman66FishBloodInDish
    [MarisAyinOnDerabananRule]
    (hasScalesHeker : Bool) : ScopedVerdict :=
  let r := applyMarisAyin .mutar (some (.assur .doraisa)) hasScalesHeker true
  match r with
  | .mutar =>
    .notApplicable .marisAyin
      ⟨"SA YD 66:9", "Visible fish scales serve as a valid Heker resolving Mar'is Ayin for fish blood"⟩
  | .assur tier =>
    .applies .marisAyin tier
      ⟨"SA YD 66:9", "Fish blood collected in a dish without scales is Assur D'Rabbanan due to Mar'is Ayin"⟩

end HalachaLib.Issurim
