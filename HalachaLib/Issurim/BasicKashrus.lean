import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Issurim.BasicKashrus` — Baseline *Ma'achalos Asuros* & *Dam* (YD 66, 79, 81)

Structured **1 se'if = 1 Lean function** with verbatim Hebrew *Shulchan Aruch* & *Rema*
text directly above every rule:
- [`seif_66_1_animalBlood`] — SA YD 66:1 (*dam behemah, chayah, v'of*)
- [`seif_66_9_fishBloodInDish`] — SA YD 66:9 (fish blood & scales *heker*)
- [`seif_66_10_humanBlood`] — SA & Rema YD 66:10 (separated human blood vs. mixture *אינו אוסר תערובתו*)
- [`seif_79_1_nonKosherAndHumanFlesh`] — SA & Rema YD 79:1 (non-kosher mammals & human flesh)
- [`seif_81_1_nonKosherMilk`] — SA YD 81:1 (non-kosher mammal milk)
- [`seif_81_7_humanMilk`] — SA YD 81:7 (expressed human milk)

Combining this module with `Siman87` via `combineVerdicts` guarantees that
single-topic exemptions (like SA YD 87:3 excluding pork from *Basar B'Chalav*)
can NEVER cause the system to rule that eating pork or animal blood in milk is `MUTAR`.
-/

namespace HalachaLib.Issurim

open HalachaLib

/-! ## Per-Se'if Evaluators (1 Se'if = 1 Lean Function, Verbatim SA/Rema Text Above) -/

/-- **SA YD 66:1 — Animal & Poultry Blood (*Dam*):**
> שולחן ערוך יורה דעה סו:א:
> "דם בהמה חיה ועוף בין טמאים בין טהורים אסור. וכן דם שליל אבל דם דגים וחגבים מותר:"
-/
def seif_66_1_animalBlood (isAnimalOrPoultry : Bool) : ScopedVerdict :=
  if isAnimalOrPoultry then
    .applies .dam .doraisa
      ⟨"Vayikra 17:10 / SA YD 66:1",
       "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat"⟩
  else
    .notApplicable .dam
      ⟨"SA YD 66:1 & 66:9",
       "Blood of fish or locusts is excluded from Torah Dam (subject to Mar'is Ayin when collected in a vessel)"⟩

/-- **SA YD 66:9 — Fish Blood Collected in a Vessel (*Mar'is Ayin*):**
> שולחן ערוך יורה דעה סו:ט:
> "דם דגים אף על פי שהוא מותר אם קבצו בכלי אסור משום מראית עין לפיכך אם ניכר שהוא מדגים כגון שיש בו קשקשים מותר:"

Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def seif_66_9_fishBloodInDish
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

/-- Backwards-compatible alias for [`seif_66_9_fishBloodInDish`]. -/
abbrev evalSiman66FishBloodInDish := @seif_66_9_fishBloodInDish

/-- **SA & Rema YD 66:10 — Human Blood (*Dam Adam*), Standalone vs. In a Mixture:**
> שולחן ערוך יורה דעה סו:י:
> "דם אדם, אם פרש ממנו אסור משום מראית עין. לפיכך אם נשך הככר בשיניו ויצא דם משיניו על גבי הככר, צריך לגרדו. אבל שבין השיניים, מוצצו."
> הגה (רמ"א):
> "וכל דם דגים ודם אדם, הואיל ומדינא שרי אינו אוסר תערובתו (מימוני פ"ו דמאכלות אסורות בשם רשב"א):"

When `isInMixture = false` (distinct separated human blood), *Mar'is Ayin* forbids it
*D'Rabbanan*. When `isInMixture = true` (mixed into food or liquid), Rema YD 66:10
explicitly rules *אינו אוסר תערובתו* (does not forbid its mixture)! -/
def seif_66_10_humanBlood (isInMixture : Bool) : ScopedVerdict :=
  if isInMixture then
    .notApplicable .marisAyin
      ⟨"Rema YD 66:10",
       "Human blood is intrinsically permitted and does not forbid its mixture (אינו אוסר תערובתו)"⟩
  else
    .applies .marisAyin .derabanan
      ⟨"SA YD 66:10",
       "Separated human blood (standalone, e.g. on bread) is Assur D'Rabbanan due to Mar'is Ayin"⟩

/-- **SA & Rema YD 79:1 — Non-Kosher Mammal Flesh & Human Flesh:**
> שולחן ערוך יורה דעה עט:א:
> "סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות..."
> הגה (רמ"א):
> "(בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג' והרב המגיד וקרבן אהרן ... דלא כמשמע בתוספות פרק אף על פי ורא״ש דבשר אדם אינו אסור מן התורה):"
-/
def seif_79_1_nonKosherAndHumanFlesh (m : MeatPortion) : ScopedVerdict :=
  match m with
  | .behemahTemeah _ =>
    .applies .maachalosAsuros .doraisa
      ⟨"Vayikra 11 / SA YD 79:1",
       "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat"⟩
  | .human .flesh =>
    .applies .maachalosAsuros .doraisa
      ⟨"Rambam Ma'achalos Asuros 2:3 / Rema YD 79:1",
       "Consuming human flesh is forbidden D'Oraisa (Issur Aseh per Rambam & Rema YD 79:1; D'Rabbanan/non-Torah per Tosafos & Rosh — fail-safe D'Oraisa)"⟩
  | .human .blood =>
    -- Blood is governed by SA/Rema YD 66:10, not YD 79:1 flesh
    .notApplicable .maachalosAsuros
      ⟨"SA YD 79:1 / 66:10",
       "Human blood is governed by YD 66:10 rather than YD 79:1 flesh"⟩
  | .behemahTehorah _ _ | .chayahTehorah _ | .ofTahor _ | .dagTahor _ | .chagavTahor _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 79:1",
       s!"Kosher species ({m.describe}) has no baseline Ma'achalos Asuros prohibition"⟩

/-- **SA YD 81:1 — Milk of Non-Kosher Mammals (*Ha'Yotzei Min Ha'Tamei Tamei*):**
> שולחן ערוך יורה דעה פא:א:
> "חלב בהמה וחיה טמאה או טריפה, וצירה, ומי רגליה -- אסורים כבשרה."
-/
def seif_81_1_nonKosherMilk (src : MammalKind) : ScopedVerdict :=
  match src with
  | .behemahTemeah =>
    .applies .maachalosAsuros .doraisa
      ⟨"Bechoros 5b / SA YD 81:1",
       "Milk of a non-kosher animal is Assur D'Oraisa to consume"⟩
  | .behemahTehorah _ | .chayahTehorah =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 81:1",
       "Milk from kosher mammal species has no baseline Ma'achalos Asuros prohibition"⟩
  | .human =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 81:7",
       "Expressed human milk is governed by SA YD 81:7 (no baseline Ma'achalos Asuros prohibition)"⟩

/-- **SA YD 81:7 — Expressed Human Milk (*Chalav Ishah*):**
> שולחן ערוך יורה דעה פא:ז:
> "חלב אשה מותר; והוא שפירש כגון שחלבתו לתוך כלי (או לתוך היד)."
-/
def seif_81_7_humanMilk : ScopedVerdict :=
  .notApplicable .maachalosAsuros
    ⟨"SA YD 81:7",
     "Expressed human milk is permitted (subject to YD 87:4 Mar'is Ayin with meat)"⟩

/-! ## Composed Module Evaluators -/

/-- Check baseline *Ma'achalos Asuros* & *Dam* on a `MeatPortion`.
`isInMixture = true` applies Rema YD 66:10 (*אינו אוסר תערובתו*) for human blood
when evaluated inside a food/liquid mixture. -/
def evalMeatBasicKashrus
    (m : MeatPortion)
    (act : MixtureAction)
    (isInMixture : Bool := false) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 79 / 66 / 87:3",
       "Ma'achalos Asuros and Dam do not forbid cooking or hana'ah"⟩
  | .eat _ =>
    match m with
    | .behemahTehorah _ .blood | .behemahTemeah .blood
    | .chayahTehorah .blood | .ofTahor .blood =>
      seif_66_1_animalBlood true
    | .dagTahor .blood | .chagavTahor .blood =>
      seif_66_1_animalBlood false
    | .human .blood =>
      seif_66_10_humanBlood isInMixture
    | .behemahTemeah .flesh | .behemahTemeah .shalilFetus | .behemahTemeah .nonFleshStructural
    | .human .flesh
    | .behemahTehorah _ .flesh | .behemahTehorah _ .shalilFetus | .behemahTehorah _ .nonFleshStructural
    | .chayahTehorah .flesh | .chayahTehorah .shalilFetus | .chayahTehorah .nonFleshStructural
    | .ofTahor .flesh | .ofTahor .eggFinished | .ofTahor .eggUnfinishedYolkOnly
    | .dagTahor .flesh | .chagavTahor .flesh =>
      seif_79_1_nonKosherAndHumanFlesh m

/-- Check baseline *Ma'achalos Asuros* on a `MilkSubstance` alone. -/
def evalMilkBasicKashrus (liq : MilkSubstance) (act : MixtureAction) : ScopedVerdict :=
  match act with
  | .cook _ | .benefit _ =>
    .notApplicable .maachalosAsuros
      ⟨"SA YD 81:1 / 87:3",
       "Non-kosher milk is not forbidden in cooking or hana'ah by Ma'achalos Asuros"⟩
  | .eat _ =>
    match liq with
    | .liveAnimalMilk .human _ | .deadAnimalMilk .human | .maleAnimalMilk .human =>
      seif_81_7_humanMilk
    | .liveAnimalMilk src _ | .deadAnimalMilk src | .maleAnimalMilk src =>
      seif_81_1_nonKosherMilk src
    | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
    | .stomachMilkKarush | .pareveSubstitute =>
      .notApplicable .maachalosAsuros
        ⟨"SA YD 81:1", "Liquid has no baseline Ma'achalos Asuros prohibition"⟩

/-- Evaluate all baseline kashrus *issurim* on a `FoodMixture` (in-mixture context). -/
def evalBasicKashrus (mix : FoodMixture) (act : MixtureAction) : List ScopedVerdict :=
  [evalMeatBasicKashrus mix.meat act true, evalMilkBasicKashrus mix.liquid act]

/-! ## Baseline Safety & Halachic Fidelity Theorems -/

/-- **Adversarial Safety Invariant (Rema YD 79:1):** Eating human flesh ALWAYS
evaluates to `.assur .doraisa` under `evalMeatBasicKashrus` (standalone or mixed). -/
theorem human_flesh_never_mutar_to_eat
    (st : MixtureState) (isInMix : Bool) :
    (evalMeatBasicKashrus (.human .flesh) (.eat st) isInMix).floorRuling = .assur .doraisa := by
  rfl

/-- **SA & Rema YD 66:10 Invariant (Human Blood):**
Separated standalone human blood is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*, SA 66:10),
whereas human blood mixed into food/liquid does NOT forbid its mixture (*אינו אוסר
תערובתו*, Rema 66:10)! -/
theorem human_blood_standalone_assur_and_mixture_mutar
    (st : MixtureState) :
    (evalMeatBasicKashrus (.human .blood) (.eat st) false).floorRuling = .assur .derabanan ∧
    (evalMeatBasicKashrus (.human .blood) (.eat st) true).floorRuling = .mutar := by
  exact ⟨rfl, rfl⟩

/-- **Adversarial Safety Invariant (SA YD 79:1 & 66:1):** Eating ANY part of a
non-kosher mammal (`behemahTemeah`) ALWAYS evaluates to `.assur .doraisa`. -/
theorem behemahTemeah_never_mutar_to_eat
    (part : MammalPart) (st : MixtureState) (isInMix : Bool) :
    (evalMeatBasicKashrus (.behemahTemeah part) (.eat st) isInMix).floorRuling = .assur .doraisa := by
  cases part <;> rfl

/-- **Cross-Torah YD 66:9 Verification:** Fish blood in a dish without scales
is `ASSUR (D'Rabbanan)` (*Mar'is Ayin*), and visible scales resolve it to `MUTAR`. -/
theorem fish_blood_scales_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule] :
    (seif_66_9_fishBloodInDish false).floorRuling = .assur .derabanan ∧
    (seif_66_9_fishBloodInDish true).floorRuling = .mutar := by
  simp [seif_66_9_fishBloodInDish, applyMarisAyin, ScopedVerdict.floorRuling]

end HalachaLib.Issurim
