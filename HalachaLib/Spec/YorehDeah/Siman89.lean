import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman89` — Shulchan Aruch Yoreh De'ah Siman 89 (Se'ifim 1–4)

Pure, human-auditable halachic specification for waiting between meat and dairy, mouth/hand
cleansing, *tavshil* (broths & dishes), and table/knife separation (SA, Rema, Shach & Taz,
YD 89:1–4). Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive per-se'if
functions ONLY — zero string literals (`Text/YorehDeah/Siman89.lean`) and zero proofs
(`Proofs/YorehDeah/Siman89.lean`).
-/

namespace HalachaLib.YorehDeah.Siman89

open HalachaLib

/-- What meat-side item was eaten or chewed first (SA & Rema YD 89:1, 89:3). -/
inductive PriorMeatItem where
  | none
  | solidMeatLivestockOrChayah
  | solidMeatPoultry
  | chewedMeatForInfant           -- SA 89:1: והלועס לתינוק צריך להמתין
  | meatFat                       -- Rema 89:3: ושומן של בשר דינו כבשר עצמו
  | meatDishOrBroth               -- SA & Rema 89:3: תבשיל של בשר (cooked with actual meat)
  | pareveCookedInMeatPot         -- Rema 89:3: אין בשר בתבשיל רק שנתבשל בקדירה של בשר
  deriving DecidableEq, Repr

/-- What dairy item was eaten first (SA & Rema YD 89:2, 89:3). -/
inductive PriorDairyItem where
  | none
  | softCheeseOrMilk              -- SA 89:2: regular milk or soft cheese
  | hardAgedCheese                -- Rema 89:2 & Shach/Taz: גבינה קשה (aged ≥ 6 months / wormy)
  | dairyDishTavshil              -- SA & Rema 89:3: תבשיל של גבינה או חלב
  deriving DecidableEq, Repr

/-- Target meat type eaten after dairy (SA YD 89:2 distinguishes livestock/chayah from poultry). -/
inductive NextMeatTarget where
  | livestockOrChayah
  | poultry
  deriving DecidableEq, Repr

/-- Target dairy type eaten after a meat *tavshil* (SA YD 89:3 distinguishes dairy *tavshil* from actual cheese). -/
inductive NextDairyTarget where
  | actualCheeseOrMilk
  | dairyTavshil
  deriving DecidableEq, Repr

/-- Cleansing food used for *kinuach* (mouth wiping, SA YD 89:2). -/
inductive KinuachFood where
  | none
  | breadOrValidSolid             -- SA 89:2: פת ... וכן בכל דבר שירצה
  | flourDatesOrLeafyVeg          -- SA 89:2: חוץ מקימחא ותמרי וירקא (invalid for kinuach)
  deriving DecidableEq, Repr

/-- Hand cleanliness status between dairy and meat (SA & Rema YD 89:2, 89:3). -/
inductive HandCleanState where
  | unwashedUninspected
  | inspectedCleanDaytime         -- SA 89:2: שיעיין ידיו ... (valid by day, not night)
  | inspectedCleanNighttime       -- SA 89:2: בלילה שאינו יכול לעיין אותם היטב צריך לרחצם
  | washedWithWater               -- SA 89:2 & Shach s.k. 6: לרחצם ודוקא במים
  | washedWithNonWaterLiquid      -- Shach s.k. 6: לא בשאר משקים
  deriving DecidableEq, Repr

/-- Scenario for Se'if 89:1 (eating dairy after meat) and Se'if 89:3 (meat broth/fat/pot). -/
structure AfterMeatScenario where
  priorMeat                     : PriorMeatItem
  nextDairy                     : NextDairyTarget := .actualCheeseOrMilk
  minutesElapsed                : Nat             := 0
  clearedAndBentched            : Bool            := false
  didKinuach                    : Bool            := false
  didHadachah                   : Bool            := false
  meatBetweenTeethRemaining     : Bool            := false
  removedMeatFromTeeth          : Bool            := false
  rinsedAfterRemovingTeethMeat  : Bool            := false
  handsWashed                   : Bool            := false
  deriving DecidableEq, Repr

/-- Scenario for Se'if 89:2 (eating meat after dairy) and Se'if 89:3 (dairy *tavshil*). -/
structure AfterDairyScenario where
  priorDairy            : PriorDairyItem
  nextMeat              : NextMeatTarget
  minutesElapsed        : Nat            := 0
  clearedAndBentched    : Bool           := false
  hands                 : HandCleanState := .unwashedUninspected
  kinuach               : KinuachFood    := .none
  hadachahWaterOrWine   : Bool           := false
  touchedByHand         : Bool           := true
  isServerShamashOnly   : Bool           := false
  deriving DecidableEq, Repr

/-- Scenario for Se'if 89:4 (tablecloth, leftover bread, and meat/dairy knives). -/
inductive SurfaceOrKnifeQuery where
  | leftoverDairyBreadOnTableBeforeMeat (breadCleared : Bool)
  | eatOppositeOnUsedTablecloth         (tableclothChanged : Bool)
  | cutColdOppositeFoodWithUsedKnife    (stuckInHardGround : Bool)
  | cutBreadForDairyWithMeatKnife       (stuckInHardGround : Bool)
  deriving DecidableEq, Repr

/-- Pure halachic outcomes for Siman 89 (citations and prose live in `Text/YorehDeah/Siman89.lean`). -/
inductive Siman89Outcome where
  | noPriorConflictPermitted
  | afterMeatWaitSatisfiedPermitted
  | afterMeatOneHourSatisfiedRema
  | afterMeatTosafosImmediatePermitted
  | afterMeatWaitInsufficientForbidden
  | afterMeatMissingBentchingForOneHourForbidden
  | afterMeatBetweenTeethUnremovedForbidden
  | afterMeatBetweenTeethNeedsRinseForbidden
  | pareveInMeatPotNoWaitPermitted
  | meatTavshilStrictWaitRequiredForbidden
  | meatTavshilSAHandwashSatisfiedPermitted
  | meatTavshilSAHandwashMissingForbidden
  | afterSoftDairyPoultryExemptPermitted
  | afterSoftDairyClearsValidPermitted
  | afterSoftDairyNeedsHandWashOrInspectionForbidden
  | afterSoftDairyNeedsValidKinuachForbidden
  | afterSoftDairyNeedsHadachahForbidden
  | afterHardCheeseWaitSatisfiedPermitted
  | afterHardCheeseWaitInsufficientForbidden
  | afterHardCheeseLenientClearsPermitted
  | afterDairyTavshilHandwashPermitted
  | afterDairyTavshilHandwashMissingForbidden
  | shamashServerExemptRemaPermitted
  | shamashServerMustWashShachForbidden
  | tableBreadClearedPermitted
  | tableBreadUncleanForbidden
  | tableclothCleanPermitted
  | tableclothReusedForbidden
  | knifeNeitzahPermittedIkkarHadin
  | knifeDedicatedCustomForbidden
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 89:1–4) -/

namespace Seif01
/-! ### Se'if 89:1 — Waiting After Meat Before Dairy (*Behemah*, *Chayah*, *Of*, & Teeth Residue)
> **שולחן ערוך יורה דעה פט:א:**
> אכל בשר אפילו של חיה ועוף לא יאכל גבינה אחריו עד שישהה שש שעות ואפילו אם שהה כשיעור אם יש בשר בין השינים צריך להסירו והלועס לתינוק צריך להמתין:
> **הגה (רמ"א):** ואם מצא אחר כך בשר שבין השינים ומסירו צריך להדיח פיו קודם שיאכל גבינה (הר"ן פכ"ה) ויש אומרים דאין צריכין להמתין שש שעות רק מיד אם סלק ובירך ברכת המזון מותר על ידי קנוח והדחה (תוס' ומרדכי פכ"ה והגהות אשיר"י והג"ה מיימוני פ"ט דמ"א וראבי"ה) והמנהג הפשוט במדינות אלו להמתין אחר אכילת הבשר שעה אחת ואוכלין אחר כך גבינה מיהו צריכים לברך גם כן ברכת המזון אחר הבשר (ע"פ הארוך והגהות ש"ד) דאז הוי כסעודה אחרת דמותר לאכול לדברי המקילין אבל בלא ברכת המזון לא מהני המתנת שעה ואין חילוק אם המתין השעה קודם ברכת המזון או אחר כך (ד"ע ממהרא"י ולאפוקי או"ה) ואם מצא בשר בין שיניו אחר השעה צריך לנקרו ולהסירו (ד"ע ממשמעות הר"ן הנ"ל) ויש אומרים דאין לברך ברכת המזון על מנת לאכול גבינה (ארוך בשם מהר"ח) אבל אין נזהרין בזה ויש מדקדקים להמתין שש שעות אחר אכילת בשר לגבינה וכן נכון לעשות: -/

/-- SA YD 89:1, Rambam MA 9:28, Rif, Shach & Rema (*v'chein nachon*) (`true`: 6 hours = 360 min)
vs. Rema (*minhag pashut*) / Tosafos (`false`: less than 6 hours). -/
class WaitSixHoursAfterMeatRule where requiresSixHours : Bool

/-- Among non-6-hour views: Rema (*minhag pashut*, `true`: 1 hour = 60 min + *Birkas HaMazon*)
vs. Tosafos & Mordechai (*י"א*, `false`: immediate after *siluk* + *Birkas HaMazon* + *kinuach* + *hadachah*). -/
class OneHourMinhagVsTosafosRule where requiresOneHour : Bool

/-- Whether the diner has satisfied the required waiting window after meat or hard cheese. -/
def waitWindowSatisfied
    [sixRule : WaitSixHoursAfterMeatRule] [oneRule : OneHourMinhagVsTosafosRule]
    (minutesElapsed : Nat) (clearedAndBentched didKinuach didHadachah : Bool) : Bool :=
  if sixRule.requiresSixHours then
    minutesElapsed ≥ 360
  else if oneRule.requiresOneHour then
    minutesElapsed ≥ 60 && clearedAndBentched
  else
    clearedAndBentched && didKinuach && didHadachah

/-- Core Se'if 89:1 rule for eating dairy after solid meat (livestock, *chayah*, *of*, or chewed for infant). -/
def seif_89_1_afterMeat
    [sixRule : WaitSixHoursAfterMeatRule] [oneRule : OneHourMinhagVsTosafosRule]
    (sc : AfterMeatScenario) : Siman89Outcome :=
  if sc.meatBetweenTeethRemaining then
    .afterMeatBetweenTeethUnremovedForbidden
  else if sc.removedMeatFromTeeth && !sc.rinsedAfterRemovingTeethMeat then
    .afterMeatBetweenTeethNeedsRinseForbidden
  else if sixRule.requiresSixHours then
    if sc.minutesElapsed ≥ 360 then .afterMeatWaitSatisfiedPermitted
    else .afterMeatWaitInsufficientForbidden
  else if oneRule.requiresOneHour then
    if !sc.clearedAndBentched then .afterMeatMissingBentchingForOneHourForbidden
    else if sc.minutesElapsed ≥ 60 then .afterMeatOneHourSatisfiedRema
    else .afterMeatWaitInsufficientForbidden
  else
    if sc.clearedAndBentched && sc.didKinuach && sc.didHadachah then
      .afterMeatTosafosImmediatePermitted
    else
      .afterMeatWaitInsufficientForbidden

end Seif01

namespace Seif02
/-! ### Se'if 89:2 — Eating Meat After Dairy (*Kinuach*, *Hadachah*, Hand Inspection, Poultry & *Gevinah Kashah*)
> **שולחן ערוך יורה דעה פט:ב:**
> אכל גבינה מותר לאכול אחריו בשר מיד ובלבד שיעיין ידיו שלא יהא שום דבר מהגבינה נדבק בהם ואם הוא בלילה שאינו יכול לעיין אותם היטב צריך לרחצם וצריך לקנח פיו ולהדיחו והקינוח הוא שילעוס פת ויקנח בו פיו יפה וכן בכל דבר שירצה חוץ מקימחא ותמרי וירקא לפי שהם נדבקים בחניכים (פירוש מקום למעלה מבית הבליעה קרוב לשינים) ואין מקנחים יפה ואחר כך ידיח פיו במים או ביין במה דברים אמורים בבשר בהמה וחיה אבל אם בא לאכול בשר עוף אחר גבינה אינו צריך לא קינוח ולא נטילה:
> **הגה (רמ"א):** ויש מחמירין אפילו בבשר אחר גבינה (מרדכי בשם מהר"ם וב"י בא"ח סימן קע"ג) וכן נוהגין כל שהגבינה קשה אין אוכלין אחריה אפילו בשר עוף כמו בגבינה אחר בשר (וכן הוא בזוהר) ויש מקילין ואין למחות רק שיעשו קנוח והדחה ונטילת ידים מיהו טוב להחמיר: -/

/-- Rema YD 89:2 (*v'chein nohagin* — hard aged/wormy cheese ≥ 6 months requires full meat-style wait
even before poultry, `true`) vs. SA / *yeish mekilin* (`false`, *kinuach* + *hadachah* + *netilas yadayim* suffice). -/
class HardCheeseRequiresWaitRule where requiresWait : Bool

def handsCleanForMeatAfterDairy : HandCleanState → Bool
  | .washedWithWater         => true
  | .inspectedCleanDaytime   => true
  | .inspectedCleanNighttime => false   -- SA 89:2: בלילה ... צריך לרחצם
  | .washedWithNonWaterLiquid => false  -- Shach 89:2 s.k. 6: ודוקא במים
  | .unwashedUninspected     => false

def validKinuachFood : KinuachFood → Bool
  | .breadOrValidSolid    => true
  | .none                 => false
  | .flourDatesOrLeafyVeg => false      -- SA 89:2: חוץ מקימחא ותמרי וירקא

/-- Core Se'if 89:2 rule for eating meat (livestock, *chayah*, or poultry) after soft or hard cheese. -/
def seif_89_2_afterDairy
    [Seif01.WaitSixHoursAfterMeatRule] [Seif01.OneHourMinhagVsTosafosRule]
    [hardRule : HardCheeseRequiresWaitRule]
    (sc : AfterDairyScenario) : Siman89Outcome :=
  match sc.priorDairy with
  | .none => .noPriorConflictPermitted
  | .hardAgedCheese =>
    if hardRule.requiresWait then
      if Seif01.waitWindowSatisfied sc.minutesElapsed sc.clearedAndBentched
          (validKinuachFood sc.kinuach) sc.hadachahWaterOrWine then
        .afterHardCheeseWaitSatisfiedPermitted
      else
        .afterHardCheeseWaitInsufficientForbidden
    else
      -- Lenient view in Rema ("רק שיעשו קנוח והדחה ונטילת ידים")
      if sc.hands != .washedWithWater then .afterSoftDairyNeedsHandWashOrInspectionForbidden
      else if !validKinuachFood sc.kinuach then .afterSoftDairyNeedsValidKinuachForbidden
      else if !sc.hadachahWaterOrWine then .afterSoftDairyNeedsHadachahForbidden
      else .afterHardCheeseLenientClearsPermitted
  | .softCheeseOrMilk =>
    match sc.nextMeat with
    | .poultry => .afterSoftDairyPoultryExemptPermitted
    | .livestockOrChayah =>
      if !handsCleanForMeatAfterDairy sc.hands then
        .afterSoftDairyNeedsHandWashOrInspectionForbidden
      else if !validKinuachFood sc.kinuach then
        .afterSoftDairyNeedsValidKinuachForbidden
      else if !sc.hadachahWaterOrWine then
        .afterSoftDairyNeedsHadachahForbidden
      else
        .afterSoftDairyClearsValidPermitted
  | .dairyDishTavshil =>
    -- Handled in Se'if 89:3; check hands/cleansing conservatively here if called directly
    if !handsCleanForMeatAfterDairy sc.hands then .afterDairyTavshilHandwashMissingForbidden
    else .afterDairyTavshilHandwashPermitted

end Seif02

namespace Seif03
/-! ### Se'if 89:3 — *Tavshil* of Meat, Meat Fat, Pareve in Meat Pot, Dairy *Tavshil*, & *Shamash*
> **שולחן ערוך יורה דעה פט:ג:**
> אכל תבשיל של בשר מותר לאכול אחריו תבשיל של גבינה והנטילה ביניהם אינה אלא רשות (ויש מצריכים נטילה) (שערים והגהות ש"ד) אבל אם בא לאכול הגבינה עצמה אחר תבשיל של בשר או הבשר עצמו אחר תבשיל של גבינה חובה ליטול ידיו:
> **הגה (רמ"א):** ושומן של בשר דינו כבשר עצמו (רשב"א סימן ש"ז ומרדכי והגהת ש"ד): ונהגו עכשיו להחמיר שלא לאכול גבינה אחר תבשיל בשר כמו אחר בשר עצמו ואין לשנות ולפרוץ גדר (ארוך וב"י) מיהו אם אין בשר בתבשיל רק שנתבשל בקדירה של בשר מותר לאכול אחריו גבינה (שם) ואין בו מנהג להחמיר וכן נוהגין לאכול בשר אחר תבשיל שיש בו גבינה או חלב מיהו יש ליטול ידיו ביניהם ואפילו לא יאכל בשר ממש רק תבשיל של בשר אחר תבשיל של גבינה אם נגע בהן בידיו (בשערים והג"ה שערי דורא): שמש המשמש בסעודה ונוגע באוכלין אינו צריך נטילה דלא הצריכו נטילה רק לאוכלים (בית יוסף בשם רש"י): -/

/-- Rema & Beis Yosef YD 89:3 (`true`: custom requires full wait after meat *tavshil* — *אין לשנות ולפרוץ גדר*)
vs. strict letter of SA 89:3 (`false`: permitted after handwashing). -/
class TavshilShelBasarRequiresWaitRule where requiresWait : Bool

/-- Shach YD 89:3 s.k. 21 (`true`: waiter touching meat & dairy foods MUST wash hands)
vs. Rema YD 89:3 citing BY/Rashi (`false`: *shamash* is exempt). -/
class ShamashRequiresHandwashRule where requiresWash : Bool

/-- Se'if 89:3 dispatch for all prior meat-side items (solid meat, fat, meat *tavshil*, or pareve in meat pot). -/
def seif_89_3_afterMeatItem
    [Seif01.WaitSixHoursAfterMeatRule] [Seif01.OneHourMinhagVsTosafosRule]
    [tavshilRule : TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) : Siman89Outcome :=
  match sc.priorMeat with
  | .none => .noPriorConflictPermitted
  | .pareveCookedInMeatPot => .pareveInMeatPotNoWaitPermitted
  | .solidMeatLivestockOrChayah | .solidMeatPoultry | .chewedMeatForInfant | .meatFat =>
    Seif01.seif_89_1_afterMeat sc
  | .meatDishOrBroth =>
    if tavshilRule.requiresWait then
      match Seif01.seif_89_1_afterMeat sc with
      | .afterMeatWaitInsufficientForbidden | .afterMeatMissingBentchingForOneHourForbidden =>
        .meatTavshilStrictWaitRequiredForbidden
      | other => other
    else
      match sc.nextDairy with
      | .dairyTavshil => .meatTavshilSAHandwashSatisfiedPermitted
      | .actualCheeseOrMilk =>
        if sc.handsWashed then .meatTavshilSAHandwashSatisfiedPermitted
        else .meatTavshilSAHandwashMissingForbidden

/-- Se'if 89:3 rule for dairy *tavshil* before meat and for a *shamash* (server) touching foods. -/
def seif_89_3_afterDairyTavshilOrShamash
    [shamashRule : ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario) : Siman89Outcome :=
  if sc.isServerShamashOnly then
    if !sc.touchedByHand || sc.hands == .washedWithWater then
      .afterDairyTavshilHandwashPermitted
    else if shamashRule.requiresWash then
      .shamashServerMustWashShachForbidden
    else
      .shamashServerExemptRemaPermitted
  else
    match sc.priorDairy with
    | .none => .noPriorConflictPermitted
    | .dairyDishTavshil =>
      if sc.touchedByHand && sc.hands != .washedWithWater then
        .afterDairyTavshilHandwashMissingForbidden
      else match sc.nextMeat with
        | .poultry => .afterDairyTavshilHandwashPermitted
        | .livestockOrChayah =>
          if !Seif02.validKinuachFood sc.kinuach then .afterSoftDairyNeedsValidKinuachForbidden
          else if !sc.hadachahWaterOrWine then .afterSoftDairyNeedsHadachahForbidden
          else .afterDairyTavshilHandwashPermitted
    | .softCheeseOrMilk | .hardAgedCheese =>
      -- Caller should route cheese to Seif02; return hand check defensively
      if sc.hands == .washedWithWater then .afterDairyTavshilHandwashPermitted
      else .afterDairyTavshilHandwashMissingForbidden

end Seif03

namespace Seif04
/-! ### Se'if 89:4 — Clearing Leftover Dairy Bread, Tablecloths, & Meat/Dairy Knives
> **שולחן ערוך יורה דעה פט:ד:**
> מי שאכל גבינה ורוצה לאכול בשר צריך לבער מעל השלחן שיורי פת שאכל עם הגבינה ואסור לאכול גבינה על מפה שאכלו בה בשר (וכן להפך אסור) (כן משמע בארוך) וכל שכן שאסור לחתוך גבינה אפילו צוננת בסכין שרגילין לחתוך בשר ולא עוד אלא אפילו הפת שאוכלים עם הגבינה אסור לחתוך בסכין שחותכין בה בשר:
> **הגה (רמ"א):** וכן להפך נמי אסור מיהו על ידי נעיצה בקרקע קשה שרי (ב"י בשם א"ח וכל בו) אבל כבר נהגו כל ישראל להיות להם שני סכינים ולרשום אחד מהם שיהא לו היכר ונהגו לרשום של חלב ואין לשנות מנהג ישראל: -/

/-- Rema YD 89:4: universal custom of dedicated marked knives (`false`: sticking in hard ground does NOT
permit l'chatchila — *אין לשנות מנהג ישראל*) vs. strict *ikkar hadin* (`true`: *ne'itzah* permits cold cutting). -/
class KnifeNeitzahPermitsInPracticeRule where permitsInPractice : Bool

/-- Core Se'if 89:4 rule for leftover bread, tablecloths, and meat/dairy knives. -/
def seif_89_4_tableclothAndKnife
    [neitzahRule : KnifeNeitzahPermitsInPracticeRule]
    (q : SurfaceOrKnifeQuery) : Siman89Outcome :=
  match q with
  | .leftoverDairyBreadOnTableBeforeMeat cleared =>
    if cleared then .tableBreadClearedPermitted else .tableBreadUncleanForbidden
  | .eatOppositeOnUsedTablecloth changed =>
    if changed then .tableclothCleanPermitted else .tableclothReusedForbidden
  | .cutColdOppositeFoodWithUsedKnife stuckInHardGround =>
    if stuckInHardGround && neitzahRule.permitsInPractice then .knifeNeitzahPermittedIkkarHadin
    else .knifeDedicatedCustomForbidden
  | .cutBreadForDairyWithMeatKnife stuckInHardGround =>
    if stuckInHardGround && neitzahRule.permitsInPractice then .knifeNeitzahPermittedIkkarHadin
    else .knifeDedicatedCustomForbidden

end Seif04

/-! ## Compose Layer — *Posek* Registry & Pure Siman 89 Evaluators -/

export Seif01 (WaitSixHoursAfterMeatRule OneHourMinhagVsTosafosRule)
export Seif02 (HardCheeseRequiresWaitRule)
export Seif03 (TavshilShelBasarRequiresWaitRule ShamashRequiresHandwashRule)
export Seif04 (KnifeNeitzahPermitsInPracticeRule)

structure Shita89 where
  waitSixHours     : WaitSixHoursAfterMeatRule
  oneHourVsTosafos : OneHourMinhagVsTosafosRule
  hardCheeseWait   : HardCheeseRequiresWaitRule
  tavshilBasarWait : TavshilShelBasarRequiresWaitRule
  shamashWash      : ShamashRequiresHandwashRule
  knifeNeitzah     : KnifeNeitzahPermitsInPracticeRule

inductive NamedPosek89 where
  | mechaber
  | remaStandard
  | remaOneHour
  | tosafos
  | shach
  deriving DecidableEq, Repr

def NamedPosek89.shita89 : NamedPosek89 → Shita89
  | .mechaber     => ⟨⟨true⟩,  ⟨true⟩,  ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | .remaStandard => ⟨⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨false⟩, ⟨false⟩⟩
  | .remaOneHour  => ⟨⟨false⟩, ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨false⟩, ⟨false⟩⟩
  | .tosafos      => ⟨⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | .shach        => ⟨⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨false⟩⟩

def allNamedPoskim89 : List NamedPosek89 :=
  [.mechaber, .remaStandard, .remaOneHour, .tosafos, .shach]

/-- Pure evaluation for eating dairy after meat / broth / fat / meat-pot pareve (SA & Rema YD 89:1, 89:3). -/
def evalAfterMeatOutcome
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule] [TavshilShelBasarRequiresWaitRule]
    (sc : AfterMeatScenario) : Siman89Outcome :=
  Seif03.seif_89_3_afterMeatItem sc

/-- Pure evaluation for eating meat after dairy / hard cheese / dairy *tavshil*, or *shamash* (SA & Rema YD 89:2–3). -/
def evalAfterDairyOutcome
    [WaitSixHoursAfterMeatRule] [OneHourMinhagVsTosafosRule]
    [HardCheeseRequiresWaitRule] [ShamashRequiresHandwashRule]
    (sc : AfterDairyScenario) : Siman89Outcome :=
  if sc.isServerShamashOnly then
    Seif03.seif_89_3_afterDairyTavshilOrShamash sc
  else
    match sc.priorDairy with
    | .dairyDishTavshil => Seif03.seif_89_3_afterDairyTavshilOrShamash sc
    | .none | .softCheeseOrMilk | .hardAgedCheese => Seif02.seif_89_2_afterDairy sc

/-- Pure evaluation for tablecloth, leftover bread, and meat/dairy knife separation (SA & Rema YD 89:4). -/
def evalSurfaceOrKnifeOutcome
    [KnifeNeitzahPermitsInPracticeRule]
    (q : SurfaceOrKnifeQuery) : Siman89Outcome :=
  Seif04.seif_89_4_tableclothAndKnife q

end HalachaLib.YorehDeah.Siman89
