import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Issurim.BasicKashrus` — Baseline *Ma'achalos Asuros* & *Dam*

Independent halachic module checking intrinsic dietary prohibitions that are
orthogonal to *Basar B'Chalav*:
- **Non-kosher mammal flesh (`behemahTemeah`)**: *Assur D'Oraisa* to eat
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

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`?
Applies to kosher/non-kosher mammals, wild game, and poultry; NOT fish or locusts. -/
def hasTorahBloodProhibition : AnimalKind → Bool
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor => true
  | .dagTahor | .chagavTahor | .human => false

/-- Check baseline *Ma'achalos Asuros* & *Dam* on the `MeatPortion` alone. -/
def evalMeatBasicKashrus (m : MeatPortion) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 79 / 66 / 87:3", "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah"⟩
  | .eat _ =>
    match m.part with
    | .blood =>
      if hasTorahBloodProhibition m.kind then
        .applies .dam .doraisa
          ⟨"Vayikra 17:10 / SA YD 66:1", "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat"⟩
      else
        .notApplicable .dam
          ⟨"SA YD 66:9", "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin in a vessel)"⟩
    | _ =>
      match m.kind with
      | .behemahTemeah =>
        .applies .maachalosAsuros .doraisa
          ⟨"Vayikra 11 / SA YD 79", "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat"⟩
      | _ =>
        .notApplicable .maachalosAsuros
          ⟨"SA YD 79", "Kosher species meat portion has no baseline Ma'achalos Asuros prohibition"⟩

/-- Check baseline *Ma'achalos Asuros* on the `MilkSubstance` alone. -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 81:1 / 87:3", "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros"⟩
  | .eat _ =>
    match liq with
    | .liveAnimalMilk .behemahTemeah _
    | .deadAnimalMilk .behemahTemeah
    | .maleAnimalMilk .behemahTemeah =>
      .applies .maachalosAsuros .doraisa
        ⟨"Bechoros 5b / SA YD 81:1", "Milk of a non-kosher animal is Assur D'Oraisa to consume"⟩
    | _ =>
      .notApplicable .maachalosAsuros
        ⟨"SA YD 81", "Liquid has no baseline Ma'achalos Asuros prohibition"⟩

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
