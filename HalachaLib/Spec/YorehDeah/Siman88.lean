import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman88` — Shulchan Aruch Yoreh De'ah Siman 88 (Se'ifim 1–2)

Pure, human-auditable halachic specification for eating meat and dairy on the same table and
*Table Heker* (SA, Rema, Shach s.k. 1–8 & Taz, YD 88:1–2). Pure types, atomic *machlokes*
typeclasses, and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman88.lean`), and zero proofs (`Proofs/YorehDeah/Siman88.lean`).
-/

namespace HalachaLib.YorehDeah.Siman88

open HalachaLib

/-- Role of the table surface (SA YD 88:1). -/
inductive TableRole where
  | eatingTable | prepOrStagingTable
  deriving DecidableEq, Repr

/-- Meat presence on the table (SA YD 88:1: livestock, *chayah*, and *of* all trigger the decree). -/
inductive TableMeatPresence where
  | none | kosherLivestock | chayahOrOf | pareveOrFish
  deriving DecidableEq, Repr

/-- Dairy presence on the table (SA YD 88:1 & Shach s.k. 1). -/
inductive TableDairyPresence where
  | none | dairy
  deriving DecidableEq, Repr

/-- Diner configuration at the table (SA YD 88:1–2, Ba'er Heitev s.k. 1, Shach s.k. 4 & Maharshal). -/
inductive DinerSetup where
  | singleDiner | twoStrangers | twoAcquainted | twoAcquaintedStrictNonSiblings
  deriving DecidableEq, Repr

/-- Candidate visual separator (*Heker*) placed between two acquainted diners (SA & Rema YD 88:2). -/
inductive TableHeker where
  | none | separateTablecloths | dedicatedUnusedBread | breadBeingEaten
  | unusualDrinkingVesselUsed | objectNotNormallyThere | objectNormallyThere
  deriving DecidableEq, Repr

/-- Consumables shared between meat and dairy diners (Rema & Shach YD 88:2 s.k. 8). -/
structure SharedConsumables where
  sharedCup      : Bool := false
  sharedBread    : Bool := false
  sharedSaltDish : Bool := false
  deriving DecidableEq, Repr

/-- Complete table-separation scenario for SA & Rema YD 88:1–2. -/
structure TableScenario where
  role   : TableRole
  meat   : TableMeatPresence
  dairy  : TableDairyPresence
  diners : DinerSetup
  heker  : TableHeker
  shared : SharedConsumables := {}
  deriving DecidableEq, Repr

/-- Pure halachic outcome for SA & Rema YD 88:1–2 table evaluation (citations attached in `Text/`). -/
inductive TableOutcome where
  | noConflict | prepTablePermitted | sharedConsumableForbidden | singleDinerForbidden
  | singleDinerHekerStrictForbidden | singleDinerHekerPermittedChochmasAdam
  | strangersPermitted | strictNonSiblingsPermittedMaharshal | hekerValidPermitted
  | missingOrInvalidHekerForbidden
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 88:1–2) -/

namespace Seif01
/-! ### Se'if 88:1 — Eating Table Prohibition (*Behemah*, *Chayah*, *Of*) vs. Staging Table
> **שולחן ערוך יורה דעה פח:א:**
> אפילו בשר חיה ועוף אסור להעלותו על שלחן שאוכל עליו גבינה שלא יבא לאכלם יחד אבל בשלחן שסודר עליו התבשיל מותר ליתן זה בצד זה:
> *(ש"ך סק"א: וה"ה איפכא גבינה אסור להעלות על שלחן שאוכל עליו בשר בהמה וחיה ועוף. ט"ז: גזירה לגזירה מדרבנן.)* -/

def isMeatPresent : TableMeatPresence → Bool
  | .kosherLivestock | .chayahOrOf => true
  | .none | .pareveOrFish          => false

def isDairyPresent : TableDairyPresence → Bool
  | .dairy => true
  | .none  => false

def hasMeatDairyConflict (m : TableMeatPresence) (d : TableDairyPresence) : Bool :=
  isMeatPresent m && isDairyPresent d

def isEatingTable : TableRole → Bool
  | .eatingTable        => true
  | .prepOrStagingTable => false
end Seif01

namespace Seif02
/-! ### Se'if 88:2 — Acquainted Diners, Strangers, *Heker* Criteria, Single Diner & Shared Consumables
> **שולחן ערוך יורה דעה פח:ב:**
> הא דאסור להעלותו על השלחן דוקא בשני בני אדם המכירים זה את זה אפילו הם מקפידים זה על זה אבל אכסנאים שאין מכירין זה את זה מותר ואפילו המכירים אם עשו שום היכר כגון שכל אחד אוכל על מפה שלו או אפילו אוכלים על מפה אחת ונותנים ביניהם פת להכירא מותר:
> **הגה (רמ"א):** ודוקא שאין אוכלין מן הפת המונח ביניהם להיכר אבל אם אוכלים ממנו לא הוי היכר דבלאו הכי הפת שאוכלין ממנו מונח על השלחן (ארוך והגהות אשיר"י) אבל אם נתנו ביניהם כלי ששותין ממנו ובלאו הכי אין דרכו להיות על השלחן הוי היכר אף על פי ששותין מן הכלי (ב"י בא"ח סימן קע"ג) וכל שכן אם נתנו שם מנורה או שאר דברים שעל השלחן דהוי היכר. ויהיו זהירים שלא לשתות מכלי אחד משום שהמאכל נדבק בכלי (הג"ה אשיר"י ואו"ה) וכל שכן שלא יאכלו מפת אחד וכן נוהגין ליחד כלי של מלח לכל אחד בפני עצמו כי לפעמים טובלים במלח ונשארו שיורי מאכל במלח:
> *(ש"ך סק"ד וט"ז: אפילו מקפידין אסור, דלא כמהרש"ל שמתיר בשאינן אחין. ש"ך סק"ו: בב"ח פסק דאם שותין ממנו לא הוי היכר ודברי הב"י והרב עיקר. ש"ך סק"ז וט"ז: מנורה דוקא כשאין דרכה להיות שם. ש"ך סק"ח: לשתות מכלי אחד או פת/מלח אחד — אפי' בשתי שולחנות ואפי' שני אכסנאים אסור.)*
>
> **מחלוקת האחרונים ביחיד האוכל לבדו על השולחן כשעשה היכר:**
> - **באר היטב יורה דעה פח:ב סק"א** (בשם בית הלל): "(נראה אפי' יחיד שיושב על השולחן ואין עמו שום אדם אפ"ה אסור משום שמא יבא לאכלם מחמת שכחה. בה"י)"
> - **ערוך השולחן יורה דעה פח:ח:** "וכן כשאוכל לבדו - אסור." *(וכן כתבו חידושי ההפלאה שם, שפת אמת שבת יג., דרכי תשובה סק"יח וכף החיים אות טז דלא מהני היכר ביחיד שאין אחר שיזכירנו.)*
> - **חכמת אדם כלל מ׳ סעיף יא:** "וגזרו דאפי' ב' בני אדם המכירים זה את זה אפילו הם מקפידים זה על זה אסורי' לאכול על שלחן אחד זה בשר וזה גבינה אא"כ עשו היכר ביניהם כגון שכ"א יאכל על מפה אחרת או שיניחו דבר המפסיק ביניהם... וכ"ש אם אוכל בפני עצמו או עם ב"ב שצריך היכר" -/

/-- Ba'er Heitev (88:2 s.k. 1), Aruch HaShulchan (88:8), Hafla'ah, Sfas Emes, Darchei Teshuvah (s.k. 18)
& Kaf HaChaim (s.k. 16) (`false`, Heker does NOT help a lone diner) vs.
Chochmas Adam (Klal 40:11) (`true`, valid Heker permits even a lone diner). -/
class SingleDinerHekerHelpsRule where hekerHelps : Bool

/-- SA YD 88:2, Shach s.k. 4 & Taz (`true`) vs. Maharshal (`false`) on strict non-siblings (*makpidin*). -/
class StrictNonSiblingsRequireHekerRule where requiresHeker : Bool

/-- Rema, Beis Yosef & Shach s.k. 6 (`true`) vs. Bach (`false`) on unusual drinking vessel used during meal. -/
class UnusualDrinkingVesselValidHekerRule where isValid : Bool

def hasSharedConsumable (sh : SharedConsumables) : Bool :=
  sh.sharedCup || sh.sharedBread || sh.sharedSaltDish

/-- Whether a `TableHeker` is even a candidate valid *Heker* (i.e., not unconditionally invalid). -/
def hasCandidateHeker : TableHeker → Bool
  | .none | .breadBeingEaten | .objectNormallyThere => false
  | .separateTablecloths | .dedicatedUnusedBread
  | .unusualDrinkingVesselUsed | .objectNotNormallyThere => true

def isValidHeker [vess : UnusualDrinkingVesselValidHekerRule] : TableHeker → Bool
  | .none                      => false
  | .separateTablecloths       => true
  | .dedicatedUnusedBread      => true
  | .breadBeingEaten           => false
  | .unusualDrinkingVesselUsed => vess.isValid
  | .objectNotNormallyThere    => true
  | .objectNormallyThere       => false

def evalTableOnEatingSurface
    [singleRule : SingleDinerHekerHelpsRule]
    [strictRule : StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule] (sc : TableScenario) : TableOutcome :=
  match sc.diners with
  | .singleDiner =>
    if !hasCandidateHeker sc.heker then .singleDinerForbidden
    else if !singleRule.hekerHelps then .singleDinerHekerStrictForbidden
    else if isValidHeker sc.heker then .singleDinerHekerPermittedChochmasAdam
    else .missingOrInvalidHekerForbidden
  | .twoStrangers => .strangersPermitted
  | .twoAcquainted =>
    if isValidHeker sc.heker then .hekerValidPermitted else .missingOrInvalidHekerForbidden
  | .twoAcquaintedStrictNonSiblings =>
    if !strictRule.requiresHeker then .strictNonSiblingsPermittedMaharshal
    else if isValidHeker sc.heker then .hekerValidPermitted
    else .missingOrInvalidHekerForbidden
end Seif02

/-! ## Compose Layer — *Posek* Registry & Pure Siman 88 Evaluator -/

export Seif02 (SingleDinerHekerHelpsRule StrictNonSiblingsRequireHekerRule UnusualDrinkingVesselValidHekerRule)

structure Shita88 where
  singleDinerHeker      : SingleDinerHekerHelpsRule := ⟨false⟩
  strictNonSiblings     : StrictNonSiblingsRequireHekerRule
  unusualDrinkingVessel : UnusualDrinkingVesselValidHekerRule

inductive NamedPosek88 where
  | mechaberRemaShach | maharshal | bach | chochmasAdam
  deriving DecidableEq, Repr

def NamedPosek88.shita88 : NamedPosek88 → Shita88
  | .mechaberRemaShach => ⟨⟨false⟩, ⟨true⟩,  ⟨true⟩⟩
  | .maharshal         => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | .bach              => ⟨⟨false⟩, ⟨true⟩,  ⟨false⟩⟩
  | .chochmasAdam      => ⟨⟨true⟩,  ⟨true⟩,  ⟨true⟩⟩

def allNamedPoskim88 : List NamedPosek88 := [.mechaberRemaShach, .maharshal, .bach, .chochmasAdam]

/-- Pure evaluation of SA & Rema YD 88:1–2 (Rule A exhaustive, zero wildcards).
Shared consumables are checked BEFORE `TableRole` and `DinerSetup` per Shach s.k. 8. -/
def evalTableOutcome
    [SingleDinerHekerHelpsRule] [StrictNonSiblingsRequireHekerRule]
    [UnusualDrinkingVesselValidHekerRule]
    (sc : TableScenario) : TableOutcome :=
  if !Seif01.hasMeatDairyConflict sc.meat sc.dairy then .noConflict
  else if Seif02.hasSharedConsumable sc.shared then .sharedConsumableForbidden
  else match sc.role with
    | .prepOrStagingTable => .prepTablePermitted
    | .eatingTable        => Seif02.evalTableOnEatingSurface sc

end HalachaLib.YorehDeah.Siman88
