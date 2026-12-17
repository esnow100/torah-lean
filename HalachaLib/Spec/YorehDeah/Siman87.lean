import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman87` — Shulchan Aruch Yoreh De'ah Siman 87 (Se'ifim 1–11)

Pure, human-auditable halachic specification for *Hilchos Basar B'Chalav* (SA, Rema, Shach & Taz,
YD 87:1–11). Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive per-se'if rules
ONLY—zero strings, zero citation prose, zero display helpers (`Text/YorehDeah/Siman87.lean`), and
zero proofs (`Proofs/YorehDeah/Siman87.lean`).
-/

namespace HalachaLib.YorehDeah.Siman87

open HalachaLib

/-- Halachic *Basar B'Chalav* classification of a `MeatPortion` (SA YD 87:2–7; Rambam MA 9:6). -/
inductive MeatBasarClass where
  | torahLivestockFlesh    -- 87:2, 87:7: Kosher-slaughtered livestock flesh or *shalil* fetus
  | neveilahLivestockFlesh -- 87:3 / Rambam MA 9:6: *Neveilah*/*treifah* kosher livestock flesh (Torah bishul; eating via Siman 79; hana'ah machlokes)
  | rabbinicMeat           -- 87:3, 87:5–7: *Chayah*, *of*, unlaid egg per 87:5, livestock bones/hide
  | excluded               -- 87:3, 87:5–6: Non-kosher animal, fish, locusts, blood, pareve egg
  deriving DecidableEq, Repr

/-- Halachic *Basar B'Chalav* classification of a `MilkSubstance` (SA YD 87:2–9). -/
inductive MilkTier where
  | torahMilk    -- 87:2–3, 87:8: Live kosher livestock milk, or raw whey (when d'oraisa)
  | rabbinicMilk -- 87:6, 87:8–9: Dead/male milk, boiled whey, liquid stomach milk (per shita)
  | chayahMilk   -- 87:3 / Rambam MA 9:4: Kosher wild game milk (Rabbinic in eating only, mutar in cooking/hana'ah)
  | nonMilk      -- 87:3–4, 87:9: Non-kosher/human milk, curdled stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-- Cheese coagulant / rennet provenance for SA & Rema YD 87:10–11. -/
inductive CheeseRennet where
  | stomachMilkSaltedCurdledKarush -- 87:10: *Karush* (*pirsha*) -> mutar
  | stomachMilkSaltedLiquidTzalul  -- 87:10: *Tzalul* salted -> needs 60x
  | kosherStomachSkinOrHaKeivah    -- 87:11: Kosher *ma'amid* -> nullified in 60x
  | forbiddenStomachSkinNeveilah   -- 87:11: Forbidden *ma'amid* -> lo batel unless *Zeh V'Zeh Gorem*
  deriving DecidableEq, Repr

/-- Pure halachic outcome for Se'if 10–11 cheese rennet evaluation (citations attached in `Text/`). -/
inductive RennetOutcome where
  | permitted | forbidden (tier : NormTier) | needsPosek (floor : NormTier)
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 87:1–11) -/

namespace Seif01
/-! ### Se'if 87:1 — Threefold Prohibition (*Bishul*, *Achilah*, *Hana'ah*) & Rema *Hana'ah* Rule
> **שולחן ערוך יורה דעה פז:א:** כתוב בתורה "לא תבשל גדי בחלב אמו" שלש פעמים; אחד לאיסור בישול, ואחד לאיסור אכילה, ואחד לאיסור הנאה. והוציא אכילה בלשון בישול לומר שאינו אסור מן התורה אלא דרך בישול אבל מדרבנן אסור בכל ענין.
> **הגה (רמ"א):** כל בשר בחלב שאינו אסור מן התורה מותר בהנאה (טור וארוך כלל ל): -/
def isFireCookedAction : MixtureAction → Bool
  | .cook .fire | .eat (.cooked .fire) | .benefit (.cooked .fire) => true
  | .cook .smoked | .cook .hotSprings | .eat (.cooked .smoked) | .eat (.cooked .hotSprings)
  | .eat .cold | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) | .benefit .cold => false

def evalTorahLivestockAction (ml : MilkTier) (act : MixtureAction) : Ruling :=
  match ml with
  | .nonMilk => .mutar
  | .torahMilk =>
    if isFireCookedAction act then .assur .doraisa
    else match act with | .cook _ | .eat _ => .assur .derabanan | .benefit _ => .mutar
  | .rabbinicMilk =>
    match act with | .cook _ | .eat _ => .assur .derabanan | .benefit _ => .mutar
  | .chayahMilk =>
    match act with | .eat _ => .assur .derabanan | .cook _ | .benefit _ => .mutar

def evalRabbinicMeatAction (ml : MilkTier) (act : MixtureAction) : Ruling :=
  match ml with
  | .nonMilk => .mutar
  | .torahMilk | .rabbinicMilk | .chayahMilk =>
    match act with | .eat _ => .assur .derabanan | .cook _ | .benefit _ => .mutar
end Seif01

namespace Seif02
/-! ### Se'if 87:2 — Kosher Domesticated Livestock (*Shor*, *Seh*, *Ez*) & Mother's Milk Invariance
> **שולחן ערוך יורה דעה פז:ב:** "גדי" לאו דוקא, דהוא הדין שור שה ועז. ולא שנא בחלב אֵם, לא שנא בחלב אחרת, אלא שדבר הכתוב בהוה: -/
def classifyLivestockFlesh (_ : KosherLivestock) : MeatBasarClass := .torahLivestockFlesh
def classifyLivestockLiveMilk (_ : KosherLivestock) (_isMother : Bool) : MilkTier := .torahMilk
end Seif02

namespace Seif03a
/-! ### Se'if 87:3a — Non-Livestock Species & *Neveilah* of a Kosher Animal Cooked in Milk
> **שולחן ערוך יורה דעה פז:ג:** אינו נוהג אלא בבשר בהמה טהורה בחלב בהמה טהורה; אבל בשר טהורה בחלב טמאה, או בשר טמאה בחלב טהורה -- מותרים בבישול ובהנאה. ובשר חיה ועוף -- אפילו בחלב טהורה -- מותר בבישול ובהנאה, ואף באכילה אינו אסור אלא מדרבנן. אבל דגים וחגבים אין בהם איסור אפילו מדרבנן:
> **רמב"ם הלכות מאכלות אסורות ט:ו:** אבל המבשל בשר מתה או חלב וכיוצא בהן בחלב לוקה על בשולו ואינו לוקה על אכילתו משום בשר בחלב שאין איסור בשר בחלב חל על איסור נבילה או איסור חלב שאין כאן לא איסור כולל ולא איסור מוסיף ולא איסור בת אחת.
> **רמב"ם פירוש המשנה כריתות ג:ד:** ולפיכך כשאנו אומרים אין איסור חל על איסור לא יחול איסור בשר בחלב על איסור נבילה ולא היה אסור בהנאה אבל הוא מותר בהנאה והאוכל ממנו לוקה משום נבילה ואין שם איסור בשר בחלב כל עיקר לפי שלא חל
> **ערוך השולחן יורה דעה פז:יב:** אין בשר בחלב נוהג אלא בבשר בהמה טהורה עם חלב בהמה טהורה, אפילו הבשר היא טריפה או נבילה, וכן החלב... וכתב הרמב"ם שם: "המבשל בשר מתה או חלב וכיוצא בהן בחלב, לוקה על בישולו, ואינו לוקה על אכילתו משום בשר בחלב..." עכ"ל, וכן אינו אסור בהנאה (בפירוש המשניות פרק ג' דכריתות).
> **שו"ת חתם סופר יורה דעה סימן צב:** והגאון בדגול מרבבה ריש סי' פ"ז כתב דהמיקל כרמב"ם לא הפסיד כיון שאין התוס' חולקים להדיא לאסור בהנאה ובודאי המורה ובא כהגאון ז"ל אין מזחיחין אותו אבל אי קמא דידי אתי אני אוסר כהגאון כנפי יונה הנ"ל וכן משמע בהרב' מן גדולי אחרונים דתרבא בחלב אסור בהנאה לתוספ' ויפה נתעורר מעלתו במה שראה בפרי מגדים בשם רשב"א דתרבא בחלב נעשה נבלה מ"הת ככל ב"בח וכן הוא ברשב"א והרא"ה בהדיא והשתא אי ס"ד לית בי' אי' הנאה ואי' אכילה נמי ליכא א"כ לענין מאי אמרינן חנ"נ מ"הת אע"כ ס"ל דאסור בהנאה מיהת וכן ראוי' להורות -/

/-- Rambam (*Perush HaMishnayos* Kerisus 3:4), Dagul Merevava (YD 87:1) & Aruch HaShulchan (87:12)
(`false`, *mutar b'hana'ah*) vs. Chasam Sofer (YD 92), Kanfei Yonah (YD 87), Pri Megadim & Rashba/Ra'ah
(`true`, *assur D'Oraisa b'hana'ah* when *neveilah* of a kosher livestock animal is fire-cooked in kosher milk). -/
class NeveilahInMilkHanaahRule where forbidsHanaah : Bool

def classifyNeveilahLivestockFlesh (_ : KosherLivestock) : MeatBasarClass := .neveilahLivestockFlesh
def classifyChayahFlesh : MeatBasarClass := .rabbinicMeat
def classifyOfFlesh : MeatBasarClass := .rabbinicMeat
def classifyChayahLiveMilk : MilkTier := .chayahMilk
def classifyExcludedSpeciesMeat : MeatBasarClass := .excluded
def classifyExcludedSpeciesMilk : MilkTier := .nonMilk

/-- Intrinsic *Basar B'Chalav* ruling for *neveilah*/*treifah* kosher livestock flesh (Rambam MA 9:6,
Rambam Kerisus 3:4, Aruch HaShulchan 87:12 vs. Chasam Sofer YD 92 / Kanfei Yonah / Rashba).
Eating is `.mutar` in *Basar B'Chalav* (*ein issur chal al issur*) while `Siman79` ALWAYS forbids eating
*D'Oraisa (Lav)* under *Neveilah* (Devarim 14:21). -/
def evalNeveilahAction [neveilahHanaah : NeveilahInMilkHanaahRule]
    (ml : MilkTier) (act : MixtureAction) : Ruling :=
  match ml with
  | .nonMilk | .chayahMilk => .mutar
  | .rabbinicMilk =>
    match act with
    | .cook _             => .assur .derabanan
    | .eat _ | .benefit _ => .mutar
  | .torahMilk =>
    match act with
    | .cook .fire                                                        => .assur .doraisa
    | .cook .smoked | .cook .hotSprings                                  => .assur .derabanan
    | .benefit (.cooked .fire)                                           =>
      if neveilahHanaah.forbidsHanaah then .assur .doraisa else .mutar
    | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings)
    | .benefit .cold                                                     => .mutar
    | .eat _                                                             => .mutar
end Seif03a

namespace Seif03b
/-! ### Se'if 87:3b — Rema 87:3 Almond Milk *Mar'is Ayin* & Visible *Heker*
> **הגה (רמ"א) יורה דעה פז:ג:** ונהגו לעשות חלב משקדים ומניחים בה בשר עוף הואיל ואינו רק מדרבנן אבל בשר בהמה יש להניח אצל החלב שקדים משום מראית העין כמו שנתבאר לעיל סימן ס"ו לענין דם (ד"ע): -/
def evalAlmondLookalike (resembled : Ruling) : MixtureAction → Option (Ruling × Bool)
  | .cook _ | .eat _ => some (resembled, true)
  | .benefit _       => none
end Seif03b

namespace Seif04
/-! ### Se'if 87:4 — Human Milk & Rema Non-Kosher Cooking *Mar'is Ayin*
> **שולחן ערוך יורה דעה פז:ד:** אסור לבשל בחלב אשה מפני מראית העין. ואם נפל לתוך התבשיל -- בטל ואין צריך שיעור:
> **הגה (רמ"א):** ונראה לפי זה דכל שכן דאסור לבשל לכתחלה בחלב טמאה או בשר טמאה בחלב טהורה (ד"ע). ודוקא בשר בהמה אבל בעוף דרבנן אין לחוש: -/
/-- SA 87:3 & Shach 87:7 (`false`) vs. Rema 87:4 (`true`): *Mar'is Ayin* on *l'chatchila* non-kosher cooking. -/
class MarisAyinOnTemeahRule where forbidsCookingLchatchila : Bool

def evalHumanMilkLookalike (resembled : Ruling) : MixtureAction → Option (Ruling × Bool)
  | .cook _ | .eat _ => some (resembled, false)
  | .benefit _       => none

def evalTemeahMilkCookLookalike [tem : MarisAyinOnTemeahRule] (resembled : Ruling) : Option (Ruling × Bool) :=
  if tem.forbidsCookingLchatchila then some (resembled, false) else none

def evalTemeahMeatCookLookalike [tem : MarisAyinOnTemeahRule] (resembled : Ruling) (isTemeahFlesh : Bool) :
    Option (Ruling × Bool) :=
  if tem.forbidsCookingLchatchila && isTemeahFlesh then some (resembled, false) else none
end Seif04

namespace Seif05
/-! ### Se'if 87:5 — Unlaid Eggs Found Inside a Hen (*Beitzim She'nimtze'u B'Of*)
> **שולחן ערוך יורה דעה פז:ה:** ביצים הנמצאים בעופות, אם הם גמורות דהיינו שיש להם חלבון וחלמון -- אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב. אבל אם אין לה אלא חלמון -- אסור לבשלם בחלב. אבל אם אכלם בפני עצמם מותר לאכול אחריהם גבינה או חלב:
> *(אין הגהת רמ"א בסעיף זה. ראה **ש"ך סק"י**: "והעליתי דלכתחלה אין לאכול בחלב אפילו אותן שנגמרו בחלמון וחלבון וקליפתן רכה עדיין אפילו אינן מעורות... אבל בדיעבד אם נתבשלו עם חלב נראה דמותר, אבל אם הן מעורות אפי' בדיעבד אסור"; וראה **ט"ז סק"ו** בשם מהרש"ל: "כל זמן שמעורה בגידין חשוב כבשר לכל מילי"; ו**ש"ך סקי"א**: "האי לבשלם ר"ל לאכלם".)* -/
abbrev UnlaidEggGeder := UnlaidEggState
/-- SA 87:5 (Mechaber = `false`) vs. Shach s.k. 10 & Taz/Maharshal s.k. 6 (`true` — even *b'dieved*). -/
class UnlaidEggMeorahBgidinRule where forbidsMeorahBgidin : Bool
/-- SA 87:5 (Mechaber = `false`) vs. Shach s.k. 10 (`true` — forbidden *l'chatchila*, permitted *b'dieved*). -/
class UnlaidEggSoftShellRule where strictLchatchila : Bool

def evalEgg [meorah : UnlaidEggMeorahBgidinRule] [soft : UnlaidEggSoftShellRule]
    (ctx : RulingContext) (st : UnlaidEggState) : MeatBasarClass :=
  if !st.hasWhite then .rabbinicMeat
  else if st.attachedToGidin then if meorah.forbidsMeorahBgidin then .rabbinicMeat else .excluded
  else if st.hasHardShell then .excluded
  else match ctx with
    | .lchatchila => if soft.strictLchatchila then .rabbinicMeat else .excluded
    | .bdieved    => .excluded
end Seif05

namespace Seif06a
/-! ### Se'if 87:6a — Blood (*Dam*), Post-Mortem Milk (*Chalav Meisah*), & Male Animal Milk (*Chalav Zachar*)
> **שולחן ערוך יורה דעה פז:ו (חלק א):** ...וכן המבשל בשר במי חלב או בחלב מתה או בחלב זכר או שבישל דם בחלב פטור ואין לוקין על אכילתו משום בשר בחלב:
> **הגה (רמ"א):** וחלב זכר לא מיקרי חלב כלל ואם נפל לתוך קדירה של בשר אינו אוסר אבל חלב מתה ומי חלב אוסרים המאכל כמו חלב עצמה ואפילו בבישול יש לאסור לכתחלה (כן משמע בארוך כלל ל"א): -/
/-- SA 87:6 (`true`, Rabbinic milk) vs. Rema 87:6 (`false`, not halachic milk at all). -/
class MaleAnimalMilkRule where isRabbinicMilk : Bool

def classifyDeadMilk : MammalKind → MilkTier
  | .behemahTehorah _ _ => .rabbinicMilk
  | .chayahTehorah _ | .behemahTemeah | .human => .nonMilk

def classifyMaleMilk [male : MaleAnimalMilkRule] : MammalKind → MilkTier
  | .behemahTehorah _ _ => if male.isRabbinicMilk then .rabbinicMilk else .nonMilk
  | .chayahTehorah _ | .behemahTemeah | .human => .nonMilk
end Seif06a

namespace Seif06b
/-! ### Se'if 87:6b — Non-Fire Cooking (*Me'ushan* & *Chamei Teveryah*)
> **שולחן ערוך יורה דעה פז:ו (חלק ב):** המעושן והמבושל בחמי טבריה אין לוקין עליו... -/
def isNonFireMethod : CookingMethod → Bool
  | .fire => false | .smoked => true | .hotSprings => true
end Seif06b

namespace Seif07
/-! ### Se'if 87:7 — *Shalil* Fetus & Non-Flesh Structural Parts
> **שולחן ערוך יורה דעה פז:ז:** המבשל שליל בחלב חייב וכן האוכלו אבל המבשל שליא או עור וגידים ועצמות ועיקרי קרנים וטלפים הרכים פטור וכן האוכלם פטור: -/
def classifyLivestockShalil (_ : KosherLivestock) (st : ShechitaStatus := .kosher) : MeatBasarClass :=
  match st with
  | .kosher              => .torahLivestockFlesh
  | .neveilah | .treifah => .neveilahLivestockFlesh

def classifyChayahShalil : MeatBasarClass := .rabbinicMeat

def classifyLivestockNonFleshStructural (_ : KosherLivestock) : MeatBasarClass := .rabbinicMeat
end Seif07

namespace Seif08
/-! ### Se'if 87:8 — Raw First-Drainage Whey (*Nesiuvai*) & Twice-Boiled Clear Whey Water
> **שולחן ערוך יורה דעה פז:ח:** יש מי שאומר דנסיובי דחלבא (פירוש חלב המתמצת מקפאון הגבינה) אינם בכלל מי חלב ואסור מן התורה אלא מי חלב היינו אחר שעושים הגבינה מבשלים הנסיובי והאוכל צף מלמעלה ולא נשאר בו אלא מים בעלמא זהו הנקרא מי חלב: -/
/-- SA 87:8 *Yesh Mi She'omer*/Mechaber/Tosafos/Rema (`true`, Torah) vs. Rambam/Rif (`false`, Rabbinic). -/
class RawWheyRule where isDoraisa : Bool

def classifyRawWhey [whey : RawWheyRule] : MilkTier := if whey.isDoraisa then .torahMilk else .rabbinicMilk
def classifyBoiledWhey : MilkTier := .rabbinicMilk
end Seif08

namespace Seif09
/-! ### Se'if 87:9 — Stomach Milk (*Tzalul* Liquid vs. *Karush* Curdled *Pirsha*)
> **שולחן ערוך יורה דעה פז:ט:** חלב הנמצא בקיבה אינו חלב ומותר לבשל בו בשר אפילו בצלול שבה (טור בשם רי"ף ורמב"ם) ויש מי שאוסר (תוס' ורא"ש ור"ת ורשב"א ור"ן). (וכן נוהגין): -/
/-- SA 87:9 Rambam/Rif/Mechaber (`false`, mutar) vs. Tosafos/Rosh/Rema (`true`, Assur D'Rabbanan). -/
class LiquidStomachMilkRule where forbidsLiquidStomachMilk : Bool

def classifyStomachMilkTzalul [stom : LiquidStomachMilkRule] : MilkTier :=
  if stom.forbidsLiquidStomachMilk then .rabbinicMilk else .nonMilk
def classifyStomachMilkKarush : MilkTier := .nonMilk
end Seif09

namespace Seif10
/-! ### Se'if 87:10 — Salted Stomach Milk Rennet
> **שולחן ערוך יורה דעה פז:י:** חלב הנמצא בקיבה (לכתחלה אין להניחו בקיבה עד שיצטנן החלב בתוך הקיבה (ארוך כלל י"ח בשם רבי שמחה והג"ה אשיר"י) אבל בדיעבד אין לחוש) שנמלח בקיבתה או שעמד בו יום אחד אסור להעמיד בו:
> **הגה (רמ"א):** ואם העמיד בו אם הוא הצלול אוסר כל הגבינות עד שיהא ששים בחלב שהעמיד נגד הקיבה האסורה ואם היה ששים בחלב הכל מותר ואם היה הקיבה קרושה אינה אוסרת כלום אפילו לא היה ששים בחלב נגד הקיבה (לדעת ר"ת) ואם היה הקיבה צלול מתחילה ונקרש יש לו דין צלול (בית יוסף בשם רשב"א ובשם הפוסקים) ויש מקילין בזה (ש"ד ובית יוסף בשם המרדכי) ובמקום הפסד יש להקל: עור הקיבה לפעמים מולחים אותו ומייבשין אותו ונעשה כעץ וממלאים אותו חלב מותר דמאחר שנתייבש הוי כעץ בעלמא ואין בו לחלוחית בשר (ב"י בשם שבלי לקט): -/
def evalKarush : RennetOutcome := .permitted
def evalSaltedTzalul (milkVol rennetVol : Nat) : RennetOutcome :=
  if hasSixtyFold milkVol rennetVol then .permitted else .forbidden .derabanan
end Seif10

namespace Seif11
/-! ### Se'if 87:11 — *Or HaKeivah* & *Neveilah* *Ma'amid* / *Zeh V'Zeh Gorem*
> **שולחן ערוך יורה דעה פז:יא:** אם העמיד גבינה בעור קיבת כשרה יש בה טעם בשר אסורה ואם לאו מותרת אבל המעמיד בעור קיבת נבילה וטריפה ובהמה טמאה אוסר בכל שהוא:
> **הגה (רמ"א):** משום דדבר האסור בעצמו ומעמיד אפילו באלף לא בטיל (כ"כ ב"י לדעת הרשב"א ור"ן) ודוקא שלא היה שם מעמיד אחר רק האסור אבל אם היה שם גם כן מעמיד היתר הוי זה וזה גורם ומותר אם איכא ששים נגד האסור (ממשמעות המרדכי): -/
def evalKosherSkin (milkVol rennetVol : Nat) (hasPermittedCoagulantAlso : Bool) : RennetOutcome :=
  match applyMaamidAndBitul false true hasPermittedCoagulantAlso milkVol rennetVol .derabanan with
  | .mutar => .permitted | .assur tier => .forbidden tier

def evalNeveilahSkin (milkVol rennetVol : Nat) (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic) : RennetOutcome :=
  if rennetVol == 0 then .permitted
  else if hasPermittedCoagulantAlso then
    match permittedAloneSufficient with
    | .vadaiTrue =>
      match applyMaamidAndBitul true true true milkVol rennetVol .doraisa with
      | .mutar => .permitted | .assur tier => .forbidden tier
    | .vadaiFalse => .forbidden .doraisa
    | .safek => if hasSixtyFold milkVol rennetVol then .needsPosek .doraisa else .forbidden .doraisa
  else
    match applyMaamidAndBitul true true false milkVol rennetVol .doraisa with
    | .mutar => .permitted | .assur tier => .forbidden tier
end Seif11

/-! ## Compose Layer — *Posek* Registry & Pure Siman 87 Evaluators -/

export Seif01  (isFireCookedAction)
export Seif03a (NeveilahInMilkHanaahRule)
export Seif04  (MarisAyinOnTemeahRule)
export Seif05  (UnlaidEggGeder UnlaidEggMeorahBgidinRule UnlaidEggSoftShellRule)
export Seif06a (MaleAnimalMilkRule)
export Seif08  (RawWheyRule)
export Seif09  (LiquidStomachMilkRule)

structure Shita87 where
  marisOnDerabanan     : MarisAyinOnDerabananRule
  marisOnTemeah        : MarisAyinOnTemeahRule
  maleMilk             : MaleAnimalMilkRule
  rawWhey              : RawWheyRule
  stomachMilk          : LiquidStomachMilkRule
  meorahBgidinEgg      : UnlaidEggMeorahBgidinRule := ⟨false⟩
  softShellEgg         : UnlaidEggSoftShellRule    := ⟨false⟩
  neveilahInMilkHanaah : NeveilahInMilkHanaahRule  := ⟨true⟩

inductive NamedPosek where
  | rambamRif
  | mechaber
  | tosafosRosh
  | rema
  | shach
  deriving DecidableEq, Repr

def NamedPosek.shita87 : NamedPosek → Shita87
  | .rambamRif   => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩,  ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | .mechaber    => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩,  ⟨true⟩,  ⟨false⟩, ⟨false⟩, ⟨false⟩, ⟨false⟩⟩
  | .tosafosRosh => ⟨⟨false⟩, ⟨false⟩, ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨false⟩, ⟨false⟩, ⟨true⟩⟩
  | .rema        => ⟨⟨false⟩, ⟨true⟩,  ⟨false⟩, ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩⟩
  | .shach       => ⟨⟨true⟩,  ⟨false⟩, ⟨false⟩, ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩,  ⟨true⟩⟩

def allNamedPoskim : List NamedPosek := [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach]

/-- Classify a species-typed `MeatPortion` for *Basar B'Chalav* (SA YD 87:2–7; Rule A exhaustive).
Biologically impossible states (cow eggs, chicken fetuses, *neveilah* fish) are unrepresentable. -/
def classifyMeat [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (m : MeatPortion) (ctx : RulingContext := .lchatchila) : MeatBasarClass :=
  match m with
  | .behemahTehorah s part st =>
    match part with
    | .flesh =>
      match st with
      | .kosher              => Seif02.classifyLivestockFlesh s
      | .neveilah | .treifah => Seif03a.classifyNeveilahLivestockFlesh s
    | .shalilFetus        => Seif07.classifyLivestockShalil s st
    | .nonFleshStructural => Seif07.classifyLivestockNonFleshStructural s
    | .blood              => .excluded
  | .chayahTehorah part _ =>
    match part with
    | .flesh              => Seif03a.classifyChayahFlesh
    | .shalilFetus        => Seif07.classifyChayahShalil
    | .nonFleshStructural | .blood => .excluded
  | .ofTahor part _ =>
    match part with
    | .flesh                 => Seif03a.classifyOfFlesh
    | .eggUnfinishedYolkOnly => .rabbinicMeat
    | .eggUnlaid st          => Seif05.evalEgg ctx st
    | .blood | .eggFinished  => .excluded
  | .behemahTemeah _ | .dagTahor _ | .chagavTahor _ | .human _ =>
    Seif03a.classifyExcludedSpeciesMeat

/-- Classify a mammal-typed `MilkSubstance` for *Basar B'Chalav* (SA & Rema YD 87:2–9; Rule A exhaustive).
Per Aruch HaShulchan YD 87:12 (`"אפילו הבשר היא טריפה או נבילה, וכן החלב"`), *Basar B'Chalav*
milk tier depends on biological species (while `Siman81` enforces *treifah*/*neveilah* milk eating). -/
def classifyMilk [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule] : MilkSubstance → MilkTier
  | .liveAnimalMilk (.behemahTehorah s _) mom => Seif02.classifyLivestockLiveMilk s mom
  | .liveAnimalMilk (.chayahTehorah _) _      => Seif03a.classifyChayahLiveMilk
  | .liveAnimalMilk .behemahTemeah _
  | .liveAnimalMilk .human _                  => Seif03a.classifyExcludedSpeciesMilk
  | .rawWheyNesiuvai                          => Seif08.classifyRawWhey
  | .deadAnimalMilk src                       => Seif06a.classifyDeadMilk src
  | .boiledClearWheyWater                     => Seif08.classifyBoiledWhey
  | .maleAnimalMilk src                       => Seif06a.classifyMaleMilk src
  | .stomachMilkTzalul                        => Seif09.classifyStomachMilkTzalul
  | .stomachMilkKarush                        => Seif09.classifyStomachMilkKarush
  | .pareveSubstitute                         => .nonMilk

/-- Intrinsic *Basar B'Chalav* ruling (before *Mar'is Ayin*, SA YD 87:1–9 & Rambam MA 9:6). -/
def intrinsicBasarBeChalav
    [NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : Ruling :=
  match classifyMeat mix.meat mix.ctx with
  | .torahLivestockFlesh    => Seif01.evalTorahLivestockAction (classifyMilk mix.liquid) act
  | .neveilahLivestockFlesh => Seif03a.evalNeveilahAction (classifyMilk mix.liquid) act
  | .rabbinicMeat           => Seif01.evalRabbinicMeatAction (classifyMilk mix.liquid) act
  | .excluded               => .mutar

/-- Visual *Mar'is Ayin* look-alike assessment for *l'chatchila* actions (Seif03b & Seif04).
**PR #5 Audit #7:** Preserves the exact `act` (`.cook m` / `.eat st`) when querying `intrinsicBasarBeChalav`
on the look-alike cow-milk/beef mixture, so eating COLD beef with almond milk resembles a *D'Rabbanan*
prohibition (splitting Shach YD 87:6 `ASSUR` vs. Rema YD 87:3 `MUTAR`) rather than falsely resembling
fire-cooked *D'Oraisa*! -/
def resembledTorahDish
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnTemeahRule] [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : Option (Ruling × Bool) :=
  match mix.ctx with
  | .bdieved => none
  | .lchatchila =>
    let cowMilk : MilkSubstance := .liveAnimalMilk (.behemahTehorah .shor) false
    let beef    : MeatPortion   := .behemahTehorah .shor .flesh
    let isTemeahFlesh : Bool :=
      match mix.meat with
      | .behemahTemeah .flesh | .behemahTemeah .shalilFetus => true
      | .behemahTemeah .nonFleshStructural | .behemahTemeah .blood => false
      | .behemahTehorah _ _ _ | .chayahTehorah _ _ | .ofTahor _ _
      | .dagTahor _ | .chagavTahor _ | .human _ => false
    match act with
    | .benefit _ => none
    | .eat st =>
      match mix.liquid with
      | .pareveSubstitute =>
        Seif03b.evalAlmondLookalike (intrinsicBasarBeChalav { mix with liquid := cowMilk } (.eat st)) (.eat st)
      | .liveAnimalMilk .human _ =>
        Seif04.evalHumanMilkLookalike (intrinsicBasarBeChalav { mix with liquid := cowMilk } (.eat st)) (.eat st)
      | .liveAnimalMilk (.behemahTehorah _ _) _ | .liveAnimalMilk (.chayahTehorah _) _
      | .liveAnimalMilk .behemahTemeah _ | .deadAnimalMilk _ | .maleAnimalMilk _
      | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul | .stomachMilkKarush => none
    | .cook m =>
      match mix.liquid with
      | .pareveSubstitute =>
        Seif03b.evalAlmondLookalike (intrinsicBasarBeChalav { mix with liquid := cowMilk } (.cook m)) (.cook m)
      | .liveAnimalMilk .human _ =>
        Seif04.evalHumanMilkLookalike (intrinsicBasarBeChalav { mix with liquid := cowMilk } (.cook m)) (.cook m)
      | .liveAnimalMilk .behemahTemeah _ | .deadAnimalMilk .behemahTemeah | .maleAnimalMilk .behemahTemeah =>
        let visualMeat := if isTemeahFlesh then beef else mix.meat
        Seif04.evalTemeahMilkCookLookalike (intrinsicBasarBeChalav { mix with meat := visualMeat, liquid := cowMilk } (.cook m))
      | .liveAnimalMilk (.behemahTehorah _ _) _ | .rawWheyNesiuvai =>
        Seif04.evalTemeahMeatCookLookalike (intrinsicBasarBeChalav { mix with meat := beef } (.cook m)) isTemeahFlesh
      | .liveAnimalMilk (.chayahTehorah _) _
      | .deadAnimalMilk (.behemahTehorah _ _) | .deadAnimalMilk (.chayahTehorah _) | .deadAnimalMilk .human
      | .maleAnimalMilk (.behemahTehorah _ _) | .maleAnimalMilk (.chayahTehorah _) | .maleAnimalMilk .human
      | .boiledClearWheyWater | .stomachMilkTzalul | .stomachMilkKarush => none

/-- Pure *Basar B'Chalav* + *Mar'is Ayin* `Ruling` (scoped ONLY to Siman 87). -/
def evalBasarBeChalavRuling
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : Ruling :=
  let base := intrinsicBasarBeChalav mix act
  match resembledTorahDish mix act with
  | none => base
  | some (resembled, hekerEff) => applyMarisAyin base (some resembled) mix.hasHeker hekerEff

/-- SA YD 87:5 & 89: Does eating this `MeatPortion` require waiting before dairy? -/
def requiresWaitBeforeDairy : MeatPortion → Bool
  | .behemahTehorah _ .flesh _ | .behemahTehorah _ .shalilFetus _ => true
  | .chayahTehorah .flesh _    | .chayahTehorah .shalilFetus _    => true
  | .ofTahor .flesh _                                             => true
  | .behemahTehorah _ .nonFleshStructural _ | .behemahTehorah _ .blood _
  | .chayahTehorah .nonFleshStructural _    | .chayahTehorah .blood _
  | .ofTahor .blood _ | .ofTahor .eggFinished _ | .ofTahor .eggUnfinishedYolkOnly _ | .ofTahor (.eggUnlaid _) _
  | .behemahTemeah _ | .dagTahor _ | .chagavTahor _ | .human _ => false

/-- Pure exact-volume cheese rennet outcome *b'dieved* (SA & Rema YD 87:10–11). -/
def evalSiman87CheeseRennetOutcome
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool) (permittedAloneSufficient : Epistemic := .vadaiTrue) : RennetOutcome :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush => Seif10.evalKarush
  | .stomachMilkSaltedLiquidTzalul  => Seif10.evalSaltedTzalul milkVol rennetVol
  | .kosherStomachSkinOrHaKeivah    => Seif11.evalKosherSkin milkVol rennetVol hasPermittedCoagulantAlso
  | .forbiddenStomachSkinNeveilah   => Seif11.evalNeveilahSkin milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient

end HalachaLib.YorehDeah.Siman87
