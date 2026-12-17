import HalachaLib.Core
import HalachaLib.YorehDeah.Siman89

/-!
# `HalachaLib.Lomdus.Siman89WaitingModels` — Pluggable *Lomdus* Comparison Layer for YD Siman 89

Demonstrates the **4th tier (`HalachaLib/Lomdus/`)**: while `Spec/YorehDeah/Siman89.lean` encodes
the normative *dinim* of SA & Rema YD 89:1–4, *Lomdus* modules encode **competing conceptual
mechanisms (*ta'amei ha'din* / *chakiros*)** over the same physical *metzius* (`WaitingMetzius`),
enabling machine-checked **nafkah minah** comparison (`compareWaitingModels`) between theories.

## Primary Sources (Verbatim Hebrew)
1. **Rashi, Chullin 105a (*d"h אסור לאכול גבינה*):**
   > משום דבשר מוציא שומן והוא נדבק בפה ומאריך בטעמו
2. **Rambam, Hilchos Ma'achalos Asuros 9:28:**
   > מי שאכל בשר בתחלה בין בשר בהמה בין בשר עוף לא יאכל אחריו חלב עד שיהיה ביניהן כדי שיעור סעודה אחרת והוא כמו שש שעות מפני הבשר של בין השינים שאינו סר בקינוח
3. **Taz, Yoreh De'ah 89:4 (deducing the *gevinah kashah* *nafkah minah* directly from Rashi vs. Rambam):**
   > לטעם הרמב"ם שזכרתי בריש הסימן שבאכילת גבינה אחר בשר הוא משום בשר שבין השינים אבל בטעם שמושך מן הבשר שבפה לא איכפת לן אפשר לומר כאן בכל גבינה לית איסור לאכול בשר אחריה דגם בבשר שבין השינים לא הוי קרינן ביה בשר אי לאו דגלי לן קרא הבשר עודנו בין שיניהם כדאיתא בגמרא מ"ה בגבינה שבין השינים לא הוי גבינה כלל ולטעם שזכרתי שהוא משום שומן פשיטא יש לאסור גם בגבינה מותלעת שטעם שלה נמשך בפה זמן רב
-/

namespace HalachaLib.Lomdus.Siman89

open HalachaLib
open HalachaLib.YorehDeah.Siman89

/-- Rich physical *metzius* record shared across all competing *Lomdus* waiting models. -/
structure WaitingMetzius where
  /-- Whether solid meat fibers entered the mouth (eaten or chewed for an infant). -/
  solidMeatFibersInMouth      : Bool := false
  /-- Whether meat was chewed for an infant without swallowing (*ha'lo'es l'tinok*). -/
  chewedWithoutSwallowing     : Bool := false
  /-- Whether fatty meat broth / *shuman* coated the palate (even with no solid fibers). -/
  lingeringMeatFatOrTaste     : Bool := false
  /-- Whether aged/wormy hard cheese (*gevinah kashah*) with lingering sharp fat was eaten. -/
  hardAgedCheeseLingeringFat  : Bool := false
  /-- Whether visible meat fibers remain lodged between the teeth right now. -/
  visibleMeatBetweenTeeth     : Bool := false
  /-- Elapsed time since eating/chewing (in minutes; 360 = 6 hours). -/
  minutesElapsed              : Nat  := 0
  /-- Whether mouth/hand cleansing (*kinuach* + *hadachah* + *netilas yadayim*) was done. -/
  performedKinuachAndHadachah : Bool := false
  deriving DecidableEq, Repr

/-- A pluggable *Lomdus* model maps a physical `WaitingMetzius` to a predicted `Ruling`. -/
structure WaitingLomdusModel where
  name     : String
  source   : String
  evaluate : WaitingMetzius → Ruling

/-- **Model 1 — Pure Rashi (*Moshach Ta'am / Shuman*, Chullin 105a):**
Waiting is triggered whenever lingering fatty taste (*shuman ha'nidbak ba'peh u'ma'arich b'ta'amo*)
persists in the mouth — covering fatty meat broth AND sharp/wormy aged cheese (Taz 89:4),
even without solid meat fibers between the teeth. -/
def rashiMoshachTaamModel : WaitingLomdusModel :=
  { name   := "Rashi (Moshach Ta'am / Shuman)"
    source := "Rashi Chullin 105a (משום דבשר מוציא שומן והוא נדבק בפה ומאריך בטעמו) & Taz YD 89:4"
    evaluate := fun m =>
      if m.visibleMeatBetweenTeeth then .assur .derabanan
      else if (m.lingeringMeatFatOrTaste || m.hardAgedCheeseLingeringFat) && m.minutesElapsed < 360 then
        .assur .derabanan
      else .mutar }

/-- **Model 2 — Pure Rambam (*Basar She'Bein Ha'Shinayim*, MA 9:28):**
Waiting is triggered strictly by solid meat fibers capable of lodging between the teeth
(*basar shel bein ha'shinayim she'eino sar b'kinuach*) — covering chewed meat for an infant
even without lingering fat, while NOT applying to fiber-free clear broth or aged cheese
(Taz YD 89:4: *בגבינה שבין השינים לא הוי גבינה כלל*). -/
def rambamBeinHaShinayimModel : WaitingLomdusModel :=
  { name   := "Rambam (Basar She'Bein Ha'Shinayim)"
    source := "Rambam MA 9:28 (מפני הבשר של בין השינים שאינו סר בקינוח) & Taz YD 89:4"
    evaluate := fun m =>
      if m.visibleMeatBetweenTeeth then .assur .derabanan
      else if (m.solidMeatFibersInMouth || m.chewedWithoutSwallowing) && m.minutesElapsed < 360 then
        .assur .derabanan
      else .mutar }

/-- **Model 3 — Normative SA & Rema Synthesis (L'Chumra Like Both *Ta'amim*):**
Enforces the union of both concerns *l'ma'aseh* (6h after solid meat, chewed meat, fatty meat broth,
AND Rema hard aged cheese). -/
def saRemaSynthesisModel : WaitingLomdusModel :=
  { name   := "SA & Rema Synthesis (Both Ta'amim L'Chumra)"
    source := "SA & Rema YD 89:1–3 (combining Rambam & Rashi stringencies l'ma'aseh)"
    evaluate := fun m =>
      if m.visibleMeatBetweenTeeth then .assur .derabanan
      else if (m.solidMeatFibersInMouth || m.chewedWithoutSwallowing ||
               m.lingeringMeatFatOrTaste || m.hardAgedCheeseLingeringFat) &&
              m.minutesElapsed < 360 then
        .assur .derabanan
      else .mutar }

/-- Result of comparing two competing *Lomdus* models on a single physical *metzius*. -/
structure LomdusDiff where
  modelA   : String
  rulingA  : Ruling
  modelB   : String
  rulingB  : Ruling
  diverges : Bool
  deriving DecidableEq, Repr

/-- Run two competing *Lomdus* models side by side on the same `WaitingMetzius`. -/
def compareWaitingModels (a b : WaitingLomdusModel) (m : WaitingMetzius) : LomdusDiff :=
  let ra := a.evaluate m
  let rb := b.evaluate m
  { modelA := a.name, rulingA := ra, modelB := b.name, rulingB := rb, diverges := ra != rb }

/-! ## Kernel-Verified *Nafkah Minah* Theorems Between Rashi and Rambam -/

/-- **Nafkah Minah 1 — Clear Fatty Meat Broth (No Solid Fibers):**
Rashi (*moshach ta'am*) forbids dairy within 6h; pure Rambam (*bein ha'shinayim*) permits. -/
theorem nafkah_minah_fatty_broth_no_fibers :
    let m : WaitingMetzius :=
      { solidMeatFibersInMouth := false
        chewedWithoutSwallowing := false
        lingeringMeatFatOrTaste := true
        minutesElapsed := 60 }
    rashiMoshachTaamModel.evaluate m = .assur .derabanan ∧
    rambamBeinHaShinayimModel.evaluate m = .mutar ∧
    (compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel m).diverges = true := by
  decide

/-- **Nafkah Minah 2 — Hard / Wormy Aged Cheese (*Gevinah Kashah*, Taz YD 89:4):**
Directly formalizes Taz YD 89:4's deduction: Rashi's lingering-fat reason forbids meat within 6h,
whereas pure Rambam's *bein ha'shinayim* reason does not apply to cheese (*לא הוי גבינה כלל*). -/
theorem nafkah_minah_hard_aged_cheese_taz_89_4 :
    let m : WaitingMetzius :=
      { hardAgedCheeseLingeringFat := true
        minutesElapsed := 60
        performedKinuachAndHadachah := true }
    rashiMoshachTaamModel.evaluate m = .assur .derabanan ∧
    rambamBeinHaShinayimModel.evaluate m = .mutar ∧
    (compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel m).diverges = true := by
  decide

/-- **Nafkah Minah 3 — Lean Meat Chewed for Infant (Fibers Only, No Lingering Fat):**
Pure Rambam (*bein ha'shinayim*) forbids within 6h because fibers lodge between the teeth;
pure Rashi (*shuman* alone, absent lingering fat) would permit. -/
theorem nafkah_minah_lean_meat_chewed_for_infant :
    let m : WaitingMetzius :=
      { solidMeatFibersInMouth := true
        chewedWithoutSwallowing := true
        lingeringMeatFatOrTaste := false
        minutesElapsed := 60 }
    rambamBeinHaShinayimModel.evaluate m = .assur .derabanan ∧
    rashiMoshachTaamModel.evaluate m = .mutar ∧
    (compareWaitingModels rashiMoshachTaamModel rambamBeinHaShinayimModel m).diverges = true := by
  decide

/-- **Universal Monotonicity:** Normative SA & Rema synthesis is NEVER more lenient than either
pure Rashi or pure Rambam on any `WaitingMetzius` whatsoever! -/
theorem saRema_dominates_rashi_and_rambam (m : WaitingMetzius) :
    (rashiMoshachTaamModel.evaluate m = .assur .derabanan →
      saRemaSynthesisModel.evaluate m = .assur .derabanan) ∧
    (rambamBeinHaShinayimModel.evaluate m = .assur .derabanan →
      saRemaSynthesisModel.evaluate m = .assur .derabanan) := by
  simp only [rashiMoshachTaamModel, rambamBeinHaShinayimModel, saRemaSynthesisModel]
  by_cases h1 : m.visibleMeatBetweenTeeth = true <;>
  by_cases h2 : m.solidMeatFibersInMouth = true <;>
  by_cases h3 : m.chewedWithoutSwallowing = true <;>
  by_cases h4 : m.lingeringMeatFatOrTaste = true <;>
  by_cases h5 : m.hardAgedCheeseLingeringFat = true <;>
  by_cases h6 : m.minutesElapsed < 360 <;>
  simp [h1, h2, h3, h4, h5, h6]

end HalachaLib.Lomdus.Siman89
