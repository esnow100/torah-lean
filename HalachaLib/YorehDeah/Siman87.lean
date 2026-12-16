import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Issurim.BasicKashrus

/-!
# `HalachaLib.YorehDeah.Siman87` — Shulchan Aruch Yoreh De'ah Siman 87 (Se'ifim 1–11)

Structured **1 se'if = 1 Lean function** with verbatim Hebrew *Shulchan Aruch*, *Rema*,
and *Shach* text directly above every se'if:
- [`seif_87_1_torahAndRabbinicBishul`] — SA & Rema YD 87:1 (*derech bishul*, *hana'ah*)
- [`seif_87_2_livestockSpecies`] — SA YD 87:2 (*shor, seh, v'ez*, mother vs. other milk)
- [`seif_87_3_speciesClassification`] & [`seif_87_3_almondMilkMarisAyin`] — SA & Rema YD 87:3 + Shach s.k. 6
- [`seif_87_4_humanAndTemeahMarisAyin`] — SA & Rema YD 87:4 (*chalav ishah* & *behemah temeah* cooking)
- [`seif_87_5_poultryEggs`] & [`seif_87_5_requiresWaitBeforeDairy`] — SA YD 87:5
- [`seif_87_6_nonFireAndSpecialMilks`] — SA & Rema YD 87:6 (*me'ushan*, *chamei Teveryah*, *chalav meisah*, *chalav zachar*, *dam*)
- [`seif_87_7_fetusAndNonFlesh`] — SA YD 87:7 (*shalil*, *shilya*, hide/bones/sinews)
- [`seif_87_8_rawWheyNesiuvai`] — SA YD 87:8 (*nesiuvai d'chalva* vs. *mei chalav*)
- [`seif_87_9_stomachMilk`] — SA & Rema YD 87:9 (*tzalul* vs. *karush*)
- [`seif_87_10_saltedStomachMilkRennet`] — SA & Rema YD 87:10
- [`seif_87_11_stomachSkinRennet`] — SA & Rema YD 87:11 (*Davar HaMa'amid* + *Zeh V'Zeh Gorem*)

Plus:
- **Soundness & Completeness Theorem** ([`evalBasarBeChalav_iff_prohibits`])
- **Trace-Guided `DisputeTree` Evaluator** ([`evalBasarBeChalavVerdictTree`], [`evalResolution`])
- **Universal *L'Kuli Alma* & Non-Empty Receipt Safety Theorems**
-/

namespace HalachaLib.YorehDeah.Siman87

open HalachaLib
open HalachaLib.Issurim

/-! ## 1. Atomic *Machlokes* Typeclasses & *Posek* Registry -/

/-- Dispute A (SA 87:3 Mechaber vs. Rema 87:4): Does *Mar'is Ayin* forbid cooking
kosher livestock in non-kosher milk (or non-kosher flesh in kosher milk) *l'chatchila*? -/
class MarisAyinOnTemeahRule where
  forbidsCookingLchatchila : Bool

/-- Dispute B (SA 87:6 Mechaber vs. Rema 87:6): Is *chalav zachar* (male animal
milk) treated as Rabbinic milk (`true`, Mechaber: *patur aval assur*) or not milk at
all (`false`, Rema: *lo mikrei chalav klal*)? -/
class MaleAnimalMilkRule where
  isRabbinicMilk : Bool

/-- Dispute C (SA 87:8 *Yesh Mi She'omer*): Is raw first-drainage cheese whey
(`rawWheyNesiuvai`) forbidden *D'Oraisa* (`true`) or only *D'Rabbanan* (`false`)? -/
class RawWheyRule where
  isDoraisa : Bool

/-- Dispute D (SA 87:9 Rif/Rambam/Mechaber vs. Tosafos/Rosh/Rema): Is clear liquid
milk found in a slaughtered kosher animal's stomach (`stomachMilkTzalul`) forbidden? -/
class LiquidStomachMilkRule where
  forbidsLiquidStomachMilk : Bool

/-- Bundled *Posek* configuration for Siman 87. -/
structure Shita87 where
  marisOnDerabanan : MarisAyinOnDerabananRule
  marisOnTemeah    : MarisAyinOnTemeahRule
  maleMilk         : MaleAnimalMilkRule
  rawWhey          : RawWheyRule
  stomachMilk      : LiquidStomachMilkRule

namespace ShitaRambamRif
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨false⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨false⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaRambamRif

namespace ShitaTosafosRosh
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨true⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaTosafosRosh

namespace ShitaMechaber
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨false⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaMechaber

namespace ShitaRema
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨true⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨false⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨true⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaRema

/- **Shach YD 87 (s.k. 6, 7, 8):** Follows Rema on 87:6/8/9, holds *Yeish Mar'is Ayin
b'Derabanan* (`true`, s.k. 6 — chicken & cold beef in almond milk need almonds), and
holds cooking non-kosher meat/milk is permitted (`false`, s.k. 7). -/
namespace ShitaShach
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule := ⟨true⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule    := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule       := ⟨false⟩
scoped instance instRawWhey        : RawWheyRule              := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule    := ⟨true⟩

def bundle : Shita87 :=
  ⟨instMarisDerabanan, instMarisTemeah, instMaleMilk, instRawWhey, instStomachMilk⟩
end ShitaShach

/-- Named *Poskim* in the Siman 87 spectrum registry. -/
inductive NamedPosek where
  | rambamRif
  | mechaber
  | tosafosRosh
  | rema
  | shach
  deriving DecidableEq, Repr

def NamedPosek.shita87 : NamedPosek → Shita87
  | .rambamRif   => ShitaRambamRif.bundle
  | .mechaber    => ShitaMechaber.bundle
  | .tosafosRosh => ShitaTosafosRosh.bundle
  | .rema        => ShitaRema.bundle
  | .shach       => ShitaShach.bundle

/-! ## 2. Conceptual Classification Layer (`MeatBasarClass` × `MilkTier`) -/

/-- Halachic *Basar B'Chalav* classification of a `MeatPortion` (SA YD 87:2–7). -/
inductive MeatBasarClass where
  | torahLivestockFlesh -- 87:2, 87:7: Kosher livestock flesh or *shalil* fetus
  | rabbinicMeat        -- 87:3, 87:5, 87:7: *Chayah*, *of*, unfinished egg, livestock bones/hide
  | excluded            -- 87:3, 87:5, 87:6: Non-kosher animal, fish, locusts, finished egg, blood, human
  deriving DecidableEq, Repr

/-- Halachic *Basar B'Chalav* classification of a `MilkSubstance` (SA YD 87:2–9). -/
inductive MilkTier where
  | torahMilk     -- 87:2, 87:8: Live kosher livestock milk, or raw whey (when d'oraisa)
  | rabbinicMilk  -- 87:6, 87:8–9: Dead/male milk, boiled whey, liquid stomach milk (per shita)
  | chayahMilk    -- Rambam MA 9:4 / Pri Chadash 87:2: Kosher wild game milk (Rabbinic in eating only)
  | nonMilk       -- 87:3–4, 87:9: Non-kosher milk, human milk, curdled stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-! ## 3. Per-Se'if Functions (1 Se'if = 1 Lean Function, Verbatim SA/Rema/Shach Text Above) -/

/-- **SA YD 87:1 — Torah *Derech Bishul* Trigger & Rema 87:1 *Hana'ah* Rule:**
> שולחן ערוך יורה דעה פז:א:
> "כתוב בתורה 'לא תבשל גדי בחלב אמו' שלש פעמים; אחד לאיסור בישול, ואחד לאיסור אכילה, ואחד לאיסור הנאה. והוציא אכילה בלשון בישול לומר שאינו אסור מן התורה אלא דרך בישול אבל מדרבנן אסור בכל ענין."
> הגה (רמ"א):
> "(כל בשר בחלב שאינו אסור מן התורה מותר בהנאה) (טור וארוך כלל ל):"
-/
def isFireCookedAction : MixtureAction → Bool
  | .cook .fire              => true
  | .eat (.cooked .fire)     => true
  | .benefit (.cooked .fire) => true
  | _                        => false

/-- **SA & Rema YD 87:1:** Combine a `MeatBasarClass`, `MilkTier`, and `MixtureAction`
into the intrinsic *Basar B'Chalav* ruling (Torah *derech bishul* vs. Rabbinic eating/cooking
vs. permitted *hana'ah* whenever non-*D'Oraisa*). -/
def seif_87_1_torahAndRabbinicBishul
    (mc : MeatBasarClass) (mt : MilkTier) (act : MixtureAction) : Ruling :=
  match mc, mt with
  | .excluded, _ | _, .nonMilk => .mutar
  | .torahLivestockFlesh, .torahMilk =>
    if isFireCookedAction act then
      .assur .doraisa
    else
      match act with
      | .cook _ | .eat _ => .assur .derabanan
      | .benefit _       => .mutar
  | .torahLivestockFlesh, .rabbinicMilk =>
    match act with
    | .cook _ | .eat _ => .assur .derabanan
    | .benefit _       => .mutar
  | .torahLivestockFlesh, .chayahMilk =>
    match act with
    | .eat _               => .assur .derabanan
    | .cook _ | .benefit _ => .mutar
  | .rabbinicMeat, .torahMilk
  | .rabbinicMeat, .rabbinicMilk
  | .rabbinicMeat, .chayahMilk =>
    match act with
    | .eat _               => .assur .derabanan
    | .cook _ | .benefit _ => .mutar

/-- **SA YD 87:2 — Kosher Domesticated Livestock (*Shor, Seh, v'Ez*) & Mother's Milk Invariance:**
> שולחן ערוך יורה דעה פז:ב:
> "'גדי' לאו דוקא, דהוא הדין שור שה ועז. ולא שנא בחלב אֵם, לא שנא בחלב אחרת, אלא שדבר הכתוב בהוה:"
-/
def seif_87_2_livestockSpecies (_species : KosherLivestock) : MeatBasarClass :=
  .torahLivestockFlesh

/-- **SA YD 87:5 — Poultry Eggs Found Inside a Hen:**
> שולחן ערוך יורה דעה פז:ה:
> "ביצים הנמצאים בעופות, אם הם גמורות דהיינו שיש להם חלבון וחלמון -- אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב. אבל אם אין לה אלא חלמון -- אסור לבשלם בחלב. אבל אם אכלם בפני עצמם מותר לאכול אחריהם גבינה או חלב:"
> ש"ך ס"ק יא: "דלבשל פשיטא דשרי דאפי' עוף גופיה נתבאר בס"ג דמותר בבישול אף מדרבנן אלא האי לבשלם ר"ל לאכלם."
-/
def seif_87_5_poultryEggs : PoultryPart → MeatBasarClass
  | .flesh                 => .rabbinicMeat
  | .eggUnfinishedYolkOnly => .rabbinicMeat
  | .eggFinished           => .excluded
  | .blood                 => .excluded

/-- **SA YD 87:5 (End):** Unfinished yolk-only egg requires NO waiting before dairy
("אבל אם אכלם בפני עצמם מותר לאכול אחריהם גבינה או חלב"). -/
def seif_87_5_requiresWaitBeforeDairy : MeatPortion → Bool
  | .behemahTehorah _ .flesh       => true
  | .behemahTehorah _ .shalilFetus => true
  | .chayahTehorah .flesh          => true
  | .ofTahor .flesh                => true
  | _                              => false

/-- Backwards-compatible alias for [`seif_87_5_requiresWaitBeforeDairy`]. -/
abbrev requiresWaitBeforeDairy := seif_87_5_requiresWaitBeforeDairy

/-- **SA YD 87:7 — Fetus (*Shalil*) vs. Non-Flesh Structural Parts (Placenta, Hide, Sinews, Bones):**
> שולחן ערוך יורה דעה פז:ז:
> "המבשל שליל בחלב חייב וכן האוכלו אבל המבשל שליא או עור וגידים ועצמות ועיקרי קרנים וטלפים הרכים פטור וכן האוכלם פטור:"
-/
def seif_87_7_fetusAndNonFlesh (isLivestock : Bool) : MammalPart → MeatBasarClass
  | .flesh              => if isLivestock then .torahLivestockFlesh else .rabbinicMeat
  | .shalilFetus        => if isLivestock then .torahLivestockFlesh else .rabbinicMeat
  | .nonFleshStructural => if isLivestock then .rabbinicMeat else .excluded
  | .blood              => .excluded -- SA YD 87:6 (*patur*; Dam checked by BasicKashrus)

/-- **SA YD 87:3 — Species Scope of *Basar B'Chalav* (Meat Classification):**
> שולחן ערוך יורה דעה פז:ג:
> "אינו נוהג אלא בבשר בהמה טהורה בחלב בהמה טהורה; אבל בשר טהורה בחלב טמאה, או בשר טמאה בחלב טהורה -- מותרים בבישול ובהנאה. ובשר חיה ועוף -- אפילו בחלב טהורה -- מותר בבישול ובהנאה, ואף באכילה אינו אסור אלא מדרבנן. אבל דגים וחגבים אין בהם איסור אפילו מדרבנן:"

Composes [`seif_87_2_livestockSpecies`], [`seif_87_5_poultryEggs`], and [`seif_87_7_fetusAndNonFlesh`]. -/
def seif_87_3_classifyMeat (m : MeatPortion) : MeatBasarClass :=
  match m with
  | .behemahTehorah s .flesh => seif_87_2_livestockSpecies s
  | .behemahTehorah _ part   => seif_87_7_fetusAndNonFlesh true part
  | .chayahTehorah part      => seif_87_7_fetusAndNonFlesh false part
  | .ofTahor part            => seif_87_5_poultryEggs part
  | .behemahTemeah _         => .excluded
  | .dagTahor _              => .excluded
  | .chagavTahor _           => .excluded
  | .human _                 => .excluded

/-- Backwards-compatible alias for [`seif_87_3_classifyMeat`]. -/
abbrev classifyMeat := seif_87_3_classifyMeat

/-- **SA & Rema YD 87:6 — *Chalav Meisah*, *Chalav Zachar*, and Twice-Boiled *Mei Chalav*:**
> שולחן ערוך יורה דעה פז:ו:
> "המעושן והמבושל בחמי טבריה אין לוקין עליו וכן המבשל בשר במי חלב או בחלב מתה או בחלב זכר או שבישל דם בחלב פטור ואין לוקין על אכילתו משום בשר בחלב:"
> הגה (רמ"א):
> "וחלב זכר לא מיקרי חלב כלל ואם נפל לתוך קדירה של בשר אינו אוסר אבל חלב מתה ומי חלב אוסרים המאכל כמו חלב עצמה ואפילו בבישול יש לאסור לכתחלה:"
-/
def seif_87_6_specialMilkTier
    [male : MaleAnimalMilkRule] : MilkSubstance → Option MilkTier
  | .deadAnimalMilk (.behemahTehorah _) => some .rabbinicMilk
  | .deadAnimalMilk .chayahTehorah      => some .nonMilk
  | .deadAnimalMilk .behemahTemeah      => some .nonMilk
  | .deadAnimalMilk .human              => some .nonMilk
  | .maleAnimalMilk (.behemahTehorah _) => some (if male.isRabbinicMilk then .rabbinicMilk else .nonMilk)
  | .maleAnimalMilk .chayahTehorah      => some .nonMilk
  | .maleAnimalMilk .behemahTemeah      => some .nonMilk
  | .maleAnimalMilk .human              => some .nonMilk
  | .boiledClearWheyWater               => some .rabbinicMilk
  | _                                   => none

/-- **SA YD 87:8 — Raw First-Drainage Cheese Whey (*Nesiuvai d'Chalva*):**
> שולחן ערוך יורה דעה פז:ח:
> "יש מי שאומר דנסיובי דחלבא (פירוש חלב המתמצת מקפאון הגבינה) אינם בכלל מי חלב ואסור מן התורה אלא מי חלב היינו אחר שעושים הגבינה מבשלים הנסיובי והאוכל צף מלמעלה ולא נשאר בו אלא מים בעלמא זהו הנקרא מי חלב:"
-/
def seif_87_8_rawWheyNesiuvai [whey : RawWheyRule] : MilkTier :=
  if whey.isDoraisa then .torahMilk else .rabbinicMilk

/-- **SA & Rema YD 87:9 — Milk Found Inside a Slaughtered Animal's Stomach (*Tzalul* vs. *Karush*):**
> שולחן ערוך יורה דעה פז:ט:
> "חלב הנמצא בקיבה אינו חלב ומותר לבשל בו בשר אפילו בצלול שבה (טור בשם רי"ף ורמב"ם) ויש מי שאוסר (תוס' ורא"ש ור"ת ורשב"א ור"ן)."
> הגה (רמ"א): "(וכן נוהגין):"
-/
def seif_87_9_stomachMilk [stom : LiquidStomachMilkRule] (isLiquidTzalul : Bool) : MilkTier :=
  if isLiquidTzalul then
    if stom.forbidsLiquidStomachMilk then .rabbinicMilk else .nonMilk
  else
    .nonMilk

/-- Classify a `MilkSubstance` for *Basar B'Chalav* purposes by composing
[`seif_87_6_specialMilkTier`], [`seif_87_8_rawWheyNesiuvai`], and [`seif_87_9_stomachMilk`].
Note on *chalav chayah* (wild game milk): governed by Rambam *Ma'achalos Asuros* 9:4,
*Pri Chadash* YD 87:2, and *Aruch HaShulchan* YD 87:9 (NOT SA 87:3). -/
def classifyMilk
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule] : MilkSubstance → MilkTier
  | .liveAnimalMilk (.behemahTehorah _) _ => .torahMilk
  | .liveAnimalMilk .chayahTehorah _      => .chayahMilk
  | .liveAnimalMilk .behemahTemeah _      => .nonMilk
  | .liveAnimalMilk .human _              => .nonMilk
  | .rawWheyNesiuvai                      => seif_87_8_rawWheyNesiuvai
  | .stomachMilkTzalul                    => seif_87_9_stomachMilk true
  | .stomachMilkKarush                    => seif_87_9_stomachMilk false
  | .pareveSubstitute                     => .nonMilk
  | liq@(.deadAnimalMilk _)               => (seif_87_6_specialMilkTier liq).getD .nonMilk
  | liq@(.maleAnimalMilk _)               => (seif_87_6_specialMilkTier liq).getD .nonMilk
  | .boiledClearWheyWater                 => .rabbinicMilk

/-- Intrinsic *Basar B'Chalav* ruling (before *Mar'is Ayin*), delegating to
[`seif_87_1_torahAndRabbinicBishul`]. -/
def intrinsicBasarBeChalav
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Ruling :=
  seif_87_1_torahAndRabbinicBishul (classifyMeat mix.meat) (classifyMilk mix.liquid) act

/-! ## 4. Visual *Mar'is Ayin* Layer (Rema 87:3 + Shach s.k. 6 & SA/Rema 87:4) -/

/-- **Rema YD 87:3 & Shach s.k. 6 — Pareve Milk Substitute (Almond Milk) *Mar'is Ayin*:**
> הגה (רמ"א יורה דעה פז:ג):
> "ונהגו לעשות חלב משקדים ומניחים בה בשר עוף הואיל ואינו רק מדרבנן אבל בשר בהמה יש להניח אצל החלב שקדים משום מראית העין כמו שנתבאר לעיל סימן ס"ו לענין דם (ד"ע):"
> ש"ך יורה דעה פז ס"ק ו:
> "ולפ"ז צ"ל דמיירי בבישול דאי לאו הכי אפילו בשר בהמה ליכא איסורא דאורייתא וא"צ להניח שקדים... אבל מהרש"ל פכ"ה סי' נ"ב למד... תרנגולת בחלב שקדים שאסור אם לא שיניח שקדים אצלו... וכן הסכימו האחרונים וכן נלפע"ד דהא אפילו במידי דרבנן חיישינן למראית העין."

Crucially, `.eat st` evaluates `resembled` using `(.eat st)` (NOT hardcoded `.cooked .fire`)!
- Cooked beef + almond milk resembles `.assur .doraisa` → requires almonds under both Rema and Shach.
- Cold beef + almond milk resembles `.assur .derabanan` → Rema (`Ein Mar'is Ayin b'Derabanan`,
  per Shach s.k. 6) needs NO almonds; Shach (`Yeish Mar'is Ayin b'Derabanan`) requires almonds!
- Chicken + almond milk resembles `.assur .derabanan` → Rema needs NO almonds; Shach requires almonds! -/
def seif_87_3_almondMilkMarisAyin
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Option (Ruling × Bool × Citation) :=
  let kosherCowMilk : MilkSubstance := .liveAnimalMilk (.behemahTehorah .shor) false
  match act with
  | .cook m =>
    let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook m)
    some (resembled, true,
      ⟨"Rema YD 87:3",
       s!"Cooking {mix.meat.describe} in pareve milk substitute (almond milk) requires a visible Heker (almonds) for Mar'is Ayin"⟩)
  | .eat st =>
    let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.eat st)
    some (resembled, true,
      ⟨"Rema YD 87:3 & Shach s.k. 6",
       s!"Eating {mix.meat.describe} with pareve milk substitute (almond milk) requires a visible Heker (almonds) for Mar'is Ayin"⟩)
  | .benefit _ => none

/-- **SA & Rema YD 87:4 — Human Milk & Non-Kosher Meat/Milk *Mar'is Ayin*:**
> שולחן ערוך יורה דעה פז:ד:
> "אסור לבשל בחלב אשה מפני מראית העין. ואם נפל לתוך התבשיל -- בטל ואין צריך שיעור:"
> הגה (רמ"א):
> "ונראה לפי זה דכל שכן דאסור לבשל לכתחלה בחלב טמאה או בשר טמאה בחלב טהורה (ד"ע). ודוקא בשר בהמה אבל בעוף דרבנן אין לחוש:"
-/
def seif_87_4_humanAndTemeahMarisAyin
    [tem : MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Option (Ruling × Bool × Citation) :=
  let kosherCowMilk : MilkSubstance := .liveAnimalMilk (.behemahTehorah .shor) false
  let kosherBeef : MeatPortion := .behemahTehorah .shor .flesh
  match mix.liquid, act with
  | .liveAnimalMilk .human _, .cook m =>
    let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook m)
    some (resembled, false,
      ⟨"SA YD 87:4",
       s!"Cooking {mix.meat.describe} in human milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
  | .liveAnimalMilk .human _, .eat st =>
    let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.eat st)
    some (resembled, false,
      ⟨"SA YD 87:4",
       s!"Eating {mix.meat.describe} with human milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
  | .liveAnimalMilk .behemahTemeah _, .cook m
  | .deadAnimalMilk .behemahTemeah, .cook m
  | .maleAnimalMilk .behemahTemeah, .cook m =>
    if tem.forbidsCookingLchatchila then
      let resembled := intrinsicBasarBeChalav { mix with liquid := kosherCowMilk } (.cook m)
      some (resembled, false,
        ⟨"Rema YD 87:4",
         s!"Cooking {mix.meat.describe} in non-kosher milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
    else
      none
  | .liveAnimalMilk (.behemahTehorah _) _, .cook m
  | .rawWheyNesiuvai, .cook m =>
    if tem.forbidsCookingLchatchila && mix.meat == .behemahTemeah .flesh then
      let resembled := intrinsicBasarBeChalav { mix with meat := kosherBeef } (.cook m)
      some (resembled, false,
        ⟨"Rema YD 87:4",
         "Cooking non-kosher mammal flesh in kosher milk is forbidden l'chatchila due to Mar'is Ayin"⟩)
    else
      none
  | _, _ => none

/-- Look-alike assessment for *l'chatchila* actions, composing
[`seif_87_3_almondMilkMarisAyin`] and [`seif_87_4_humanAndTemeahMarisAyin`]. -/
def resembledTorahDish
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Option (Ruling × Bool × Citation) :=
  match mix.ctx with
  | .bdieved => none
  | .lchatchila =>
    match mix.liquid with
    | .pareveSubstitute => seif_87_3_almondMilkMarisAyin mix act
    | _                 => seif_87_4_humanAndTemeahMarisAyin mix act

/-- Pure *Basar B'Chalav* + *Mar'is Ayin* `Ruling` (scoped ONLY to Siman 87!). -/
def evalBasarBeChalavRuling
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : Ruling :=
  let base := intrinsicBasarBeChalav mix act
  match resembledTorahDish mix act with
  | none => base
  | some (resembled, hekerEff, _) =>
    applyMarisAyin base (some resembled) mix.hasHeker hekerEff

/-- Specific se'if-level citation for intrinsic *Basar B'Chalav* rulings (SA YD 87:1–9).
Always uses `mix.meat.describe` so poultry/wild game are never mislabeled as kosher livestock. -/
private def intrinsicCitation
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction)
    (r : Ruling) : Citation :=
  match r with
  | .assur .doraisa =>
    match mix.liquid with
    | .rawWheyNesiuvai =>
      ⟨"SA YD 87:8 (Yesh Mi She'omer)", "Raw first-drainage cheese whey (nesiuvai) is treated as Torah-tier milk"⟩
    | _ =>
      match mix.meat with
      | .behemahTehorah _ .shalilFetus =>
        ⟨"SA YD 87:7", "Fetus found inside a slaughtered kosher animal (shalil) has full Torah meat status"⟩
      | _ =>
        ⟨"SA YD 87:1–2", s!"Fire-cooked {mix.meat.describe} with kosher livestock milk is Assur D'Oraisa"⟩
  | .assur .derabanan =>
    match mix.liquid with
    | .maleAnimalMilk (.behemahTehorah _) =>
      ⟨"SA YD 87:6 (Mechaber)", s!"Male animal milk (chalav zachar) with {mix.meat.describe} is exempt from lashes (patur) but Assur D'Rabbanan"⟩
    | .deadAnimalMilk (.behemahTehorah _) =>
      ⟨"SA YD 87:6", s!"Dead animal milk (chalav meisah) is Assur D'Rabbanan with {mix.meat.describe}"⟩
    | .rawWheyNesiuvai =>
      ⟨"Rambam / Rif (YD 87:8)", s!"Raw whey with {mix.meat.describe} is treated as Rabbinic milk rather than Torah-tier milk"⟩
    | .boiledClearWheyWater =>
      ⟨"SA YD 87:6 & 87:8", s!"Twice-boiled clear whey water with {mix.meat.describe} is Assur D'Rabbanan"⟩
    | .stomachMilkTzalul =>
      ⟨"Tosafos / Rosh / Rema YD 87:9", s!"Clear liquid milk found in a slaughtered animal's stomach with {mix.meat.describe} is Assur D'Rabbanan"⟩
    | .liveAnimalMilk .chayahTehorah _ =>
      ⟨"Rambam Ma'achalos Asuros 9:4 / Pri Chadash YD 87:2 / Aruch HaShulchan 87:9",
       s!"Wild game (chayah) milk is Assur D'Rabbanan to eat with {mix.meat.describe}"⟩
    | _ =>
      match mix.meat with
      | .chayahTehorah .flesh | .chayahTehorah .shalilFetus =>
        ⟨"SA YD 87:3", "Wild game (chayah) is Assur D'Rabbanan to eat with milk"⟩
      | .ofTahor .flesh =>
        ⟨"SA YD 87:3", "Poultry (of) is Assur D'Rabbanan to eat with milk"⟩
      | .ofTahor .eggUnfinishedYolkOnly =>
        ⟨"SA YD 87:5", "Unfinished yolk-only egg inside a hen is Assur D'Rabbanan to eat with milk"⟩
      | .behemahTehorah _ .nonFleshStructural =>
        ⟨"SA YD 87:7", "Non-flesh livestock parts (bones, hide, sinews, placenta) are Assur D'Rabbanan to eat with milk"⟩
      | _ =>
        match act with
        | .cook .smoked | .eat (.cooked .smoked) =>
          ⟨"SA YD 87:6", "Smoking (me'ushan) is not Torah derech bishul -> Assur D'Rabbanan"⟩
        | .cook .hotSprings | .eat (.cooked .hotSprings) =>
          ⟨"SA YD 87:6", "Hot springs (Chamei Teveryah) is not Torah derech bishul -> Assur D'Rabbanan"⟩
        | .eat .cold =>
          ⟨"SA YD 87:1", "Eating uncooked meat and milk together is Assur D'Rabbanan"⟩
        | _ =>
          ⟨"SA YD 87:1–9", "Rabbinic Basar B'Chalav applies"⟩
  | .mutar =>
    match mix.liquid with
    | .maleAnimalMilk (.behemahTehorah _) =>
      if !male.isRabbinicMilk then
        ⟨"Rema YD 87:6", "Male animal milk is not considered milk at all -> permitted even to eat"⟩
      else
        ⟨"SA YD 87:6 & Rema 87:1", "Rabbinic male animal milk is permitted in this action"⟩
    | .stomachMilkTzalul =>
      if !stom.forbidsLiquidStomachMilk then
        ⟨"SA / Rambam / Rif YD 87:9", "Liquid milk found in a slaughtered animal's stomach is not halachic milk -> permitted"⟩
      else
        ⟨"Rema YD 87:1 & 87:9", "Rabbinic liquid stomach milk is permitted in this action"⟩
    | .stomachMilkKarush =>
      ⟨"SA YD 87:9", "Curdled stomach milk (karush) is mere pirsha -> permitted"⟩
    | _ =>
      match mix.meat with
      | .behemahTemeah _ =>
        ⟨"SA YD 87:3", "Non-kosher mammal (behemah temeah) is excluded from Basar B'Chalav (Ma'achalos Asuros evaluated separately)"⟩
      | .behemahTehorah _ .blood | .chayahTehorah .blood | .ofTahor .blood =>
        ⟨"SA YD 87:6", "Blood is excluded from Basar B'Chalav (Dam evaluated separately by BasicKashrus)"⟩
      | .dagTahor _ | .chagavTahor _ =>
        ⟨"SA YD 87:3", "Fish and kosher locusts are excluded from Basar B'Chalav"⟩
      | .ofTahor .eggFinished =>
        ⟨"SA YD 87:5", "Fully formed egg (white + yolk) is pareve -> excluded from Basar B'Chalav"⟩
      | .human _ =>
        ⟨"SA YD 87:3", "Human tissue/blood is excluded from Basar B'Chalav (YD 79:1 / 66:10 evaluated separately)"⟩
      | _ =>
        match act with
        | .benefit _ =>
          ⟨"Rema YD 87:1", "Any Basar B'Chalav mixture that is not Assur D'Oraisa is permitted in hana'ah"⟩
        | _ =>
          let _ := whey
          ⟨"SA YD 87:1–9", "Basar B'Chalav prohibition does not apply to this combination/action"⟩

/-- Citation-bearing `ScopedVerdict` for Siman 87 (*Basar B'Chalav* & its *Mar'is Ayin*).
Never claims global permissibility—returns `.notApplicable` when Siman 87 does not forbid. -/
def evalBasarBeChalavVerdict
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : ScopedVerdict :=
  let base := intrinsicBasarBeChalav mix act
  match base with
  | .assur tier =>
    .applies .basarBeChalav tier (intrinsicCitation mix act (.assur tier))
  | .mutar =>
    match resembledTorahDish mix act with
    | none =>
      .notApplicable .basarBeChalav (intrinsicCitation mix act .mutar)
    | some (resembled, hekerEff, cite) =>
      match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        .notApplicable .marisAyin
          ⟨cite.source, "Mar'is Ayin does not prohibit here (Heker present or resembled case is not D'Oraisa under Ein Mar'is Ayin b'Derabanan)"⟩
      | .assur tier =>
        .applies .marisAyin tier cite

/-! ## 5. Declarative Inductive Proof System + Soundness & Completeness Theorem -/

/-- Declarative halachic derivation relation (`Prop`) for Siman 87:1–9. -/
inductive BasarBeChalavProhibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : NormTier → Prop where
  | torah_fire_cooked :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = true →
      BasarBeChalavProhibits mix act .doraisa
  | rabbinic_non_fire_livestock :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = false →
      (match act with | .benefit _ => False | _ => True) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_milk_with_livestock :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .rabbinicMilk →
      (match act with | .benefit _ => False | _ => True) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_chayah_milk_eat :
      classifyMeat mix.meat = .torahLivestockFlesh →
      classifyMilk mix.liquid = .chayahMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_meat_eat :
      classifyMeat mix.meat = .rabbinicMeat →
      classifyMilk mix.liquid ≠ .nonMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | maris_ayin_rule
      (resembled : Ruling) (hekerEff : Bool) (cite : Citation) (t : NormTier) :
      intrinsicBasarBeChalav mix act = .mutar →
      resembledTorahDish mix act = some (resembled, hekerEff, cite) →
      applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .assur t →
      BasarBeChalavProhibits mix act t

private theorem intrinsic_eq_assur_implies_prohibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier)
    (h : intrinsicBasarBeChalav mix act = .assur t) :
    BasarBeChalavProhibits mix act t := by
  unfold intrinsicBasarBeChalav seif_87_1_torahAndRabbinicBishul at h
  cases hm : classifyMeat mix.meat <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at h
  · cases hf : isFireCookedAction act
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases act with
      | cook _ => cases h; exact .rabbinic_non_fire_livestock hm hl hf trivial
      | eat _ => cases h; exact .rabbinic_non_fire_livestock hm hl hf trivial
      | benefit _ => cases h
    · simp only [hf, ↓reduceIte] at h
      cases h; exact .torah_fire_cooked hm hl hf
  · cases act with
    | cook _ => cases h; exact .rabbinic_milk_with_livestock hm hl trivial
    | eat _ => cases h; exact .rabbinic_milk_with_livestock hm hl trivial
    | benefit _ => cases h
  · cases act with
    | cook _ => cases h
    | eat s => cases h; exact .rabbinic_chayah_milk_eat hm hl ⟨s, rfl⟩
    | benefit _ => cases h
  · cases h
  · cases act with
    | cook _ => cases h
    | eat s => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit _ => cases h
  · cases act with
    | cook _ => cases h
    | eat s => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit _ => cases h
  · cases act with
    | cook _ => cases h
    | eat s => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit _ => cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

/-- **Soundness & Completeness Theorem for Siman 87:**
`evalBasarBeChalavRuling mix act = .assur t ↔ BasarBeChalavProhibits mix act t`. -/
theorem evalBasarBeChalav_iff_prohibits
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier) :
    evalBasarBeChalavRuling mix act = .assur t ↔ BasarBeChalavProhibits mix act t := by
  constructor
  · intro h_eval
    unfold evalBasarBeChalavRuling at h_eval
    cases hb : intrinsicBasarBeChalav mix act with
    | assur t' =>
      cases hr : resembledTorahDish mix act with
      | none =>
        simp only [hb, hr] at h_eval; cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        simp only [hb, hr, applyMarisAyin] at h_eval; cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
    | mutar =>
      cases hr : resembledTorahDish mix act with
      | none => simp only [hb, hr] at h_eval; cases h_eval
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        simp only [hb, hr] at h_eval
        exact .maris_ayin_rule resembled hekerEff cite t hb hr h_eval
  · intro h_deriv
    unfold evalBasarBeChalavRuling
    cases h_deriv with
    | torah_fire_cooked hm hl hf =>
      have hb : intrinsicBasarBeChalav mix act = .assur .doraisa := by
        simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl, hf]
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he, c⟩; simp [hb, applyMarisAyin]
    | rabbinic_non_fire_livestock hm hl hf hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl, hf]
        | eat _ => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl, hf]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he, c⟩; simp [hb, applyMarisAyin]
    | rabbinic_milk_with_livestock hm hl hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
        | eat _ => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he, c⟩; simp [hb, applyMarisAyin]
    | rabbinic_chayah_milk_eat hm hl heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he, c⟩; simp [hb, applyMarisAyin]
    | rabbinic_meat_eat hm hlne heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        cases hl : classifyMilk mix.liquid with
        | nonMilk => exact False.elim (hlne hl)
        | torahMilk => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
        | rabbinicMilk => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
        | chayahMilk => simp [intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he, c⟩; simp [hb, applyMarisAyin]
    | maris_ayin_rule resembled hekerEff cite t' hb hr hma =>
      simp [hb, hr, hma]

/-! ## 6. Full Multi-Issur Psak & Trace-Guided Dispute Resolution -/

/-- **Full Combined Psak**: Evaluates BOTH baseline kashrus (*Ma'achalos Asuros* &
*Dam*) AND Siman 87 (*Basar B'Chalav* + *Mar'is Ayin*) and merges them safely via
`combineVerdicts` with complete citation receipts. -/
def evalFullPsak
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (act : MixtureAction) : PsakResult :=
  combineVerdicts (evalBasicKashrus mix act ++ [evalBasarBeChalavVerdict mix act])

def evalFullPsakWithShita (s : Shita87) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  letI := s.marisOnDerabanan
  letI := s.marisOnTemeah
  letI := s.maleMilk
  letI := s.rawWhey
  letI := s.stomachMilk
  evalFullPsak mix act

def evalFullPsakForPosek (p : NamedPosek) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  evalFullPsakWithShita p.shita87 mix act

def allNamedPoskim : List NamedPosek :=
  [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach]

def poskimWhoPermit (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => (evalFullPsakForPosek p mix act).ruling.isPermitted)

def poskimWhoForbid (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => !(evalFullPsakForPosek p mix act).ruling.isPermitted)

/-- Dispute metadata for *Mar'is Ayin* on *D'Rabbanan* prohibitions:
- `true` (*Yeish Mar'is Ayin b'Derabanan*): **Shach (YD 87:6)**, **Maharshal** (chicken & cold beef in almond milk require almonds).
- `false` (*Ein Mar'is Ayin b'Derabanan*): **Rema (YD 87:3)**, **Pri Chadash**. -/
def disputeMarisAyinOnDerabanan : DisputeMeta :=
  { id           := "Core.marisAyinOnDerabanan"
    title        := "Mar'is Ayin on D'Rabbanan Prohibitions"
    source       := "Rema YD 87:3 vs. Shach YD 87:6 & Maharshal"
    trueLabel    := "Yeish Mar'is Ayin b'Derabanan (applies to chicken & cold beef in almond milk)"
    trueAnchors  := ["Shach (YD 87:6)", "Maharshal (Yam Shel Shlomo Chullin 8:52)"]
    falseLabel   := "Ein Mar'is Ayin b'Derabanan (almonds needed only for cooked livestock meat)"
    falseAnchors := ["Rema (YD 87:3)", "Pri Chadash"] }

def disputeMarisAyinOnTemeah : DisputeMeta :=
  { id           := "YD87:4.marisAyinOnTemeah"
    title        := "Cooking Non-Kosher Meat/Milk L'Chatchila (Mar'is Ayin)"
    source       := "SA YD 87:3 & Shach 87:7 vs. Rema YD 87:4"
    trueLabel    := "Forbidden l'chatchila due to Mar'is Ayin (kal v'chomer from human milk)"
    trueAnchors  := ["Rema (YD 87:4)"]
    falseLabel   := "Permitted to cook (no Basar B'Chalav and no Mar'is Ayin on cooking alone)"
    falseAnchors := ["Mechaber (SA 87:3)", "Rambam/Rif", "Tosafos/Rosh", "Shach (YD 87:7)"] }

def disputeMaleAnimalMilk : DisputeMeta :=
  { id           := "YD87:6.maleAnimalMilk"
    title        := "Male Animal Milk (Chalav Zachar)"
    source       := "SA & Rema YD 87:6"
    trueLabel    := "Treated as Rabbinic milk (patur aval assur D'Rabbanan)"
    trueAnchors  := ["Mechaber (SA 87:6)", "Rambam/Rif", "Tosafos/Rosh"]
    falseLabel   := "Not halachic milk at all (mutar even to eat)"
    falseAnchors := ["Rema (YD 87:6)", "Shach (YD 87:16 on human male)"] }

def disputeRawWhey : DisputeMeta :=
  { id           := "YD87:8.rawWheyNesiuvai"
    title        := "Raw First-Drainage Cheese Whey (Nesiuvai d'Chalva)"
    source       := "SA YD 87:8 (Yesh Mi She'omer)"
    trueLabel    := "Torah-tier milk (Assur D'Oraisa)"
    trueAnchors  := ["Mechaber (SA 87:8)", "Tosafos/Rosh", "Rema", "Shach"]
    falseLabel   := "Rabbinic-tier milk (Assur D'Rabbanan)"
    falseAnchors := ["Rambam/Rif"] }

def disputeLiquidStomachMilk : DisputeMeta :=
  { id           := "YD87:9.liquidStomachMilk"
    title        := "Liquid Milk Found in Slaughtered Animal's Stomach (Tzalul)"
    source       := "SA & Rema YD 87:9"
    trueLabel    := "Assur D'Rabbanan"
    trueAnchors  := ["Tosafos/Rosh", "Rema (YD 87:9)", "Shach"]
    falseLabel   := "Not halachic milk (mutar)"
    falseAnchors := ["Mechaber (SA 87:9)", "Rambam/Rif"] }

def Shita87.toValuation (s : Shita87) (id : String) : Bool :=
  if id == disputeMarisAyinOnDerabanan.id then s.marisOnDerabanan.appliesOnDerabanan
  else if id == disputeMarisAyinOnTemeah.id then s.marisOnTemeah.forbidsCookingLchatchila
  else if id == disputeMaleAnimalMilk.id then s.maleMilk.isRabbinicMilk
  else if id == disputeRawWhey.id then s.rawWhey.isDoraisa
  else if id == disputeLiquidStomachMilk.id then s.stomachMilk.forbidsLiquidStomachMilk
  else false

/-- Lazily query ONLY the single milk *machlokes* axis (0 or 1 axis!) relevant to `liq`. -/
def askMilkShita (liq : MilkSubstance) :
    DisputeTree (MaleAnimalMilkRule × RawWheyRule × LiquidStomachMilkRule) :=
  match liq with
  | .rawWheyNesiuvai => do
    let b ← DisputeTree.ask disputeRawWhey
    pure (⟨true⟩, ⟨b⟩, ⟨false⟩)
  | .maleAnimalMilk (.behemahTehorah _) => do
    let b ← DisputeTree.ask disputeMaleAnimalMilk
    pure (⟨b⟩, ⟨true⟩, ⟨false⟩)
  | .stomachMilkTzalul => do
    let b ← DisputeTree.ask disputeLiquidStomachMilk
    pure (⟨true⟩, ⟨true⟩, ⟨b⟩)
  | .liveAnimalMilk _ _
  | .deadAnimalMilk _
  | .maleAnimalMilk .chayahTehorah
  | .maleAnimalMilk .behemahTemeah
  | .maleAnimalMilk .human
  | .boiledClearWheyWater
  | .stomachMilkKarush
  | .pareveSubstitute =>
    pure (⟨true⟩, ⟨true⟩, ⟨false⟩)

private def consultsMarisAyinOnTemeah (mix : FoodMixture) (act : MixtureAction) : Bool :=
  match mix.ctx with
  | .bdieved => false
  | .lchatchila =>
    match act with
    | .eat _ | .benefit _ => false
    | .cook _ =>
      match mix.liquid with
      | .liveAnimalMilk .behemahTemeah _
      | .deadAnimalMilk .behemahTemeah
      | .maleAnimalMilk .behemahTemeah => true
      | .liveAnimalMilk (.behemahTehorah _) _
      | .rawWheyNesiuvai =>
        mix.meat == .behemahTemeah .flesh
      | .liveAnimalMilk .chayahTehorah _
      | .liveAnimalMilk .human _
      | .deadAnimalMilk (.behemahTehorah _)
      | .deadAnimalMilk .chayahTehorah
      | .deadAnimalMilk .human
      | .maleAnimalMilk (.behemahTehorah _)
      | .maleAnimalMilk .chayahTehorah
      | .maleAnimalMilk .human
      | .boiledClearWheyWater
      | .stomachMilkTzalul
      | .stomachMilkKarush
      | .pareveSubstitute => false

/-- Trace-guided `DisputeTree` evaluator for Siman 87 (*Basar B'Chalav* + *Mar'is Ayin*). -/
def evalBasarBeChalavVerdictTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree ScopedVerdict := do
  let mws ← askMilkShita mix.liquid
  letI := mws.1
  letI := mws.2.1
  letI := mws.2.2
  let base := intrinsicBasarBeChalav mix act
  match base with
  | .assur tier =>
    pure (.applies .basarBeChalav tier (intrinsicCitation mix act (.assur tier)))
  | .mutar => do
    let tem ←
      if consultsMarisAyinOnTemeah mix act then do
        let b ← DisputeTree.ask disputeMarisAyinOnTemeah
        pure (MarisAyinOnTemeahRule.mk b)
      else
        pure (MarisAyinOnTemeahRule.mk false)
    letI := tem
    match resembledTorahDish mix act with
    | none =>
      pure (.notApplicable .basarBeChalav (intrinsicCitation mix act .mutar))
    | some (resembled, hekerEff, cite) => do
      let maRule ←
        match resembled with
        | .assur .derabanan => do
          let b ← DisputeTree.ask disputeMarisAyinOnDerabanan
          pure (MarisAyinOnDerabananRule.mk b)
        | .assur .doraisa | .mutar =>
          pure (MarisAyinOnDerabananRule.mk false)
      letI := maRule
      match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        pure (.notApplicable .marisAyin
          ⟨cite.source, "Mar'is Ayin does not prohibit here (Heker present or resembled case is not D'Oraisa under Ein Mar'is Ayin b'Derabanan)"⟩)
      | .assur tier =>
        pure (.applies .marisAyin tier cite)

private theorem askMilkShita_eval_rawWhey (v : String → Bool) :
    (askMilkShita .rawWheyNesiuvai).eval v = (⟨true⟩, ⟨v disputeRawWhey.id⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_maleMilk (s : KosherLivestock) (v : String → Bool) :
    (askMilkShita (.maleAnimalMilk (.behemahTehorah s))).eval v =
      (⟨v disputeMaleAnimalMilk.id⟩, ⟨true⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_stomachMilk (v : String → Bool) :
    (askMilkShita .stomachMilkTzalul).eval v =
      (⟨true⟩, ⟨true⟩, ⟨v disputeLiquidStomachMilk.id⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem classifyMilk_askMilkShita (liq : MilkSubstance) (v : String → Bool) :
    @classifyMilk
      ((askMilkShita liq).eval v).1
      ((askMilkShita liq).eval v).2.1
      ((askMilkShita liq).eval v).2.2
      liq =
    @classifyMilk
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      liq := by
  cases liq with
  | liveAnimalMilk src _ | deadAnimalMilk src =>
    cases src <;> rfl
  | maleAnimalMilk src =>
    cases src with
    | behemahTehorah s => rw [askMilkShita_eval_maleMilk]; rfl
    | chayahTehorah | behemahTemeah | human => rfl
  | rawWheyNesiuvai => rw [askMilkShita_eval_rawWhey]; rfl
  | stomachMilkTzalul => rw [askMilkShita_eval_stomachMilk]; rfl
  | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute => rfl

private theorem intrinsicBasarBeChalav_askMilkShita
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    @intrinsicBasarBeChalav
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @intrinsicBasarBeChalav
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  simp only [intrinsicBasarBeChalav, classifyMilk_askMilkShita]

private theorem intrinsicCitation_askMilkShita
    (mix : FoodMixture) (act : MixtureAction) (r : Ruling) (v : String → Bool) :
    @intrinsicCitation
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act r =
    @intrinsicCitation
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act r := by
  cases r with
  | assur t => cases t <;> rfl
  | mutar =>
    rcases mix with ⟨meat, liq, heker, ctx⟩
    cases liq with
    | liveAnimalMilk src _ | deadAnimalMilk src => cases src <;> rfl
    | maleAnimalMilk src =>
      cases src with
      | behemahTehorah s => rw [askMilkShita_eval_maleMilk]; rfl
      | chayahTehorah | behemahTemeah | human => rfl
    | rawWheyNesiuvai => rw [askMilkShita_eval_rawWhey]; rfl
    | stomachMilkTzalul => rw [askMilkShita_eval_stomachMilk]; rfl
    | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute => rfl

private theorem resembledTorahDish_ask
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    @resembledTorahDish
      ⟨if consultsMarisAyinOnTemeah mix act then v disputeMarisAyinOnTemeah.id else false⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  rcases mix with ⟨meat, liq, heker, ctx⟩
  cases ctx with
  | bdieved => rfl
  | lchatchila =>
    cases act with
    | benefit _ =>
      cases liq <;> simp [resembledTorahDish, seif_87_3_almondMilkMarisAyin, seif_87_4_humanAndTemeahMarisAyin]
    | eat _ =>
      cases liq with
      | pareveSubstitute =>
        simp [resembledTorahDish, seif_87_3_almondMilkMarisAyin, intrinsicBasarBeChalav, classifyMilk]
      | liveAnimalMilk src _ =>
        cases src <;> simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, intrinsicBasarBeChalav, classifyMilk]
      | deadAnimalMilk _ | maleAnimalMilk _ | rawWheyNesiuvai
      | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin]
    | cook _ =>
      cases liq with
      | pareveSubstitute =>
        simp [resembledTorahDish, seif_87_3_almondMilkMarisAyin, intrinsicBasarBeChalav, classifyMilk]
      | rawWheyNesiuvai =>
        rw [askMilkShita_eval_rawWhey]
        simp only [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, consultsMarisAyinOnTemeah]
        by_cases hm : (meat == .behemahTemeah .flesh) = true <;> simp [hm] <;> rfl
      | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin]
      | liveAnimalMilk src _ =>
        cases src with
        | behemahTehorah _ =>
          simp only [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, consultsMarisAyinOnTemeah]
          by_cases hm : (meat == .behemahTemeah .flesh) = true <;>
            simp [hm, intrinsicBasarBeChalav, classifyMilk]
        | behemahTemeah =>
          simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, consultsMarisAyinOnTemeah, intrinsicBasarBeChalav, classifyMilk]
        | human =>
          simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, intrinsicBasarBeChalav, classifyMilk]
        | chayahTehorah =>
          simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin]
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src with
        | behemahTemeah =>
          simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, consultsMarisAyinOnTemeah, intrinsicBasarBeChalav, classifyMilk]
        | behemahTehorah _ | chayahTehorah | human =>
          simp [resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin]

private theorem resembledTorahDish_ask_false
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (h : consultsMarisAyinOnTemeah mix act = false) :
    @resembledTorahDish
      ⟨false⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  have hr := resembledTorahDish_ask mix act v
  rw [h] at hr
  exact hr

private theorem resembledTorahDish_ask_true
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (h : consultsMarisAyinOnTemeah mix act = true) :
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      mix act =
    @resembledTorahDish
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act := by
  have hr := resembledTorahDish_ask mix act v
  rw [h] at hr
  exact hr

/-- **Exact Trace Equivalence Theorem (`Siman87`):**
Evaluating `evalBasarBeChalavVerdictTree mix act` under ANY valuation `v` yields
the EXACT same `ScopedVerdict` as `evalBasarBeChalavVerdict mix act`. -/
theorem evalBasarBeChalavVerdictTree_eval
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    (evalBasarBeChalavVerdictTree mix act).eval v =
      @evalBasarBeChalavVerdict
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        mix act := by
  unfold evalBasarBeChalavVerdictTree evalBasarBeChalavVerdict
  simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind]
  have h_intr := intrinsicBasarBeChalav_askMilkShita mix act v
  have h_cite := intrinsicCitation_askMilkShita mix act
  rw [h_intr]
  cases hbase : @intrinsicBasarBeChalav
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      mix act with
  | assur tier =>
    simp only [DisputeTree.eval_leaf, h_cite (.assur tier)]
  | mutar =>
    cases htem : consultsMarisAyinOnTemeah mix act
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_bind]
      rw [DisputeTree.eval_leaf, resembledTorahDish_ask_false mix act v htem]
      cases hre : @resembledTorahDish
          ⟨v disputeMarisAyinOnTemeah.id⟩
          ⟨v disputeMaleAnimalMilk.id⟩
          ⟨v disputeRawWhey.id⟩
          ⟨v disputeLiquidStomachMilk.id⟩
          mix act with
      | none =>
        simp only [DisputeTree.eval_leaf, h_cite .mutar]
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        cases resembled with
        | mutar => simp [applyMarisAyin]
        | assur t =>
          cases t with
          | doraisa =>
            cases mix.hasHeker <;> cases hekerEff <;> simp [applyMarisAyin]
          | derabanan =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
            rw [DisputeTree.eval_leaf]
            cases @applyMarisAyin ⟨v disputeMarisAyinOnDerabanan.id⟩ .mutar (some (.assur .derabanan)) mix.hasHeker hekerEff <;> rfl
    · simp only [↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_ask]
      rw [DisputeTree.eval_leaf, resembledTorahDish_ask_true mix act v htem]
      cases hre : @resembledTorahDish
          ⟨v disputeMarisAyinOnTemeah.id⟩
          ⟨v disputeMaleAnimalMilk.id⟩
          ⟨v disputeRawWhey.id⟩
          ⟨v disputeLiquidStomachMilk.id⟩
          mix act with
      | none =>
        simp only [DisputeTree.eval_leaf, h_cite .mutar]
      | some val =>
        rcases val with ⟨resembled, hekerEff, cite⟩
        cases resembled with
        | mutar => simp [applyMarisAyin]
        | assur t =>
          cases t with
          | doraisa =>
            cases mix.hasHeker <;> cases hekerEff <;> simp [applyMarisAyin]
          | derabanan =>
            simp only [DisputeTree.eval_bind, DisputeTree.eval_ask]
            rw [DisputeTree.eval_leaf]
            cases @applyMarisAyin ⟨v disputeMarisAyinOnDerabanan.id⟩ .mutar (some (.assur .derabanan)) mix.hasHeker hekerEff <;> rfl

/-- Trace-guided multi-issur `DisputeTree` combining `BasicKashrus` + `Siman87`. -/
def evalFullPsakTree (mix : FoodMixture) (act : MixtureAction) : DisputeTree PsakResult :=
  combineVerdictTrees
    ((evalBasicKashrus mix act).map DisputeTree.leaf ++ [evalBasarBeChalavVerdictTree mix act])

theorem evalFullPsakTree_eval_outcomeKey
    (s : Shita87) (mix : FoodMixture) (act : MixtureAction) :
    ((evalFullPsakTree mix act).eval s.toValuation).outcomeKey =
    (evalFullPsakWithShita s mix act).outcomeKey := by
  rcases s with ⟨⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩⟩
  unfold evalFullPsakTree evalFullPsakWithShita evalFullPsak
  rw [combineVerdictTrees_eval_outcomeKey]
  have h1 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnDerabanan.id = b1 := rfl
  have h2 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMarisAyinOnTemeah.id = b2 := rfl
  have h3 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeMaleAnimalMilk.id = b3 := rfl
  have h4 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeRawWhey.id = b4 := rfl
  have h5 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩).toValuation disputeLiquidStomachMilk.id = b5 := rfl
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
             Function.comp_def, DisputeTree.eval_leaf, List.map_id',
             evalBasarBeChalavVerdictTree_eval]
  rw [h1, h2, h3, h4, h5]

/-- Primary dispute-driven query API for Siman 87 + `BasicKashrus`. -/
def evalResolution (mix : FoodMixture) (act : MixtureAction) : HalachicResolution :=
  (evalFullPsakTree mix act).toResolution

theorem evalResolution_kuliAlma_universal_outcome
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).outcomeKey =
    (evalFullPsakWithShita s2 mix act).outcomeKey := by
  rw [← evalFullPsakTree_eval_outcomeKey s1 mix act,
      ← evalFullPsakTree_eval_outcomeKey s2 mix act]
  exact DisputeTree.toResolution_kuliAlma_universal_outcome
    (evalFullPsakTree mix act) h_kuli s1.toValuation s2.toValuation

theorem evalResolution_kuliAlma_universal
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).ruling =
    (evalFullPsakWithShita s2 mix act).ruling :=
  congrArg Prod.fst (evalResolution_kuliAlma_universal_outcome mix act h_kuli s1 s2)

/-- **Zero-Empty-Citation Guarantee (`Siman87`):** Every position returned by
`evalResolution mix act` is mathematically guaranteed to have non-empty receipts. -/
theorem evalResolution_nonempty_receipts (mix : FoodMixture) (act : MixtureAction) :
    ∀ p ∈ (evalResolution mix act).positions, p.result.receipts ≠ [] := by
  unfold evalResolution evalFullPsakTree
  apply combineVerdictTrees_nonempty_receipts
  simp [evalBasicKashrus]

/-! ## 7. Se'if 10 & Se'if 11: Rennet, Exact 60× Arithmetic & *Posek* Boundary -/

inductive CheeseRennet where
  | stomachMilkSaltedCurdledKarush  -- Rema 87:10: *Karush* (*pirsha*) -> mutar
  | stomachMilkSaltedLiquidTzalul   -- Rema 87:10: *Tzalul* salted -> needs 60x
  | kosherStomachSkinOrHaKeivah     -- SA 87:11: Kosher *ma'amid* -> nullified in 60x
  | forbiddenStomachSkinNeveilah    -- SA & Rema 87:11: Forbidden *ma'amid* -> lo batel unless *Zeh V'Zeh Gorem*
  deriving DecidableEq, Repr

/-- **SA & Rema YD 87:10 — Cheese Set with Salted/Soaked Stomach Milk (*B'Dieved*):**
> שולחן ערוך יורה דעה פז:י:
> "חלב הנמצא בקיבה שנמלח בקיבתה או שעמד בו יום אחד אסור להעמיד בו:"
> הגה (רמ"א):
> "ואם העמיד בו אם הוא הצלול אוסר כל הגבינות עד שיהא ששים בחלב שהעמיד נגד הקיבה האסורה ואם היה ששים בחלב הכל מותר ואם היה הקיבה קרושה אינה אוסרת כלום אפילו לא היה ששים בחלב נגד הקיבה (לדעת ר"ת):"
-/
def seif_87_10_saltedStomachMilkRennet
    (isLiquidTzalul : Bool)
    (milkVol rennetVol : Nat) : ScopedVerdict :=
  if !isLiquidTzalul then
    .notApplicable .basarBeChalav
      ⟨"Rema YD 87:10", "Curdled stomach milk (karush) is mere pirsha; permitted b'dieved even without 60x"⟩
  else if hasSixtyFold milkVol rennetVol then
    .notApplicable .basarBeChalav
      ⟨"Rema YD 87:10", "Salted liquid stomach milk (tzalul) is nullified in 60x milk b'dieved"⟩
  else
    .applies .basarBeChalav .derabanan
      ⟨"Rema YD 87:10", "Salted liquid stomach milk (tzalul) without 60x forbids the cheese D'Rabbanan"⟩

/-- **SA & Rema YD 87:11 — Cheese Set with Stomach Skin (*Or HaKeivah*), *Davar HaMa'amid*, & *Zeh V'Zeh Gorem*:**
> שולחן ערוך יורה דעה פז:יא:
> "אם העמיד גבינה בעור קיבת כשרה יש בה טעם בשר אסורה ואם לאו מותרת אבל המעמיד בעור קיבת נבילה וטריפה ובהמה טמאה אוסר בכל שהוא:"
> הגה (רמ"א):
> "משום דדבר האסור בעצמו ומעמיד אפילו באלף לא בטיל (כ"כ ב"י לדעת הרשב"א ור"ן) ודוקא שלא היה שם מעמיד אחר רק האסור אבל אם היה שם גם כן מעמיד היתר הוי זה וזה גורם ומותר אם איכא ששים נגד האיסור (ממשמעות המרדכי):"

Guards `rennetVol == 0` up front so zero forbidden rennet NEVER forbids even when
`permittedAloneSufficient = .vadaiFalse`! -/
def seif_87_11_stomachSkinRennet
    (isIntrinsicallyForbidden : Bool)
    (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) : ScopedVerdict :=
  if rennetVol == 0 then
    .notApplicable (if isIntrinsicallyForbidden then .maachalosAsuros else .basarBeChalav)
      ⟨"SA YD 87:11", "Zero rennet volume present -> no prohibition"⟩
  else if !isIntrinsicallyForbidden then
    match applyMaamidAndBitul false true hasPermittedCoagulantAlso milkVol rennetVol .derabanan with
    | .mutar =>
      .notApplicable .basarBeChalav
        ⟨"SA YD 87:11", "Kosher stomach skin is not intrinsically forbidden, so it is nullified in 60x"⟩
    | .assur tier =>
      .applies .basarBeChalav tier
        ⟨"SA YD 87:11", "Kosher stomach skin without 60x imparts meat taste to the cheese"⟩
  else if hasPermittedCoagulantAlso then
    match permittedAloneSufficient with
    | .vadaiTrue =>
      match applyMaamidAndBitul true true true milkVol rennetVol .doraisa with
      | .mutar =>
        .notApplicable .maachalosAsuros
          ⟨"Rema YD 87:11", "Zeh V'Zeh Gorem with independently sufficient permitted coagulant restores 60x bitul b'dieved"⟩
      | .assur tier =>
        .applies .maachalosAsuros tier
          ⟨"Rema YD 87:11", "Even with Zeh V'Zeh Gorem, fewer than 60x permitted volume forbids the cheese"⟩
    | .vadaiFalse =>
      .applies .maachalosAsuros .doraisa
        ⟨"SA & Shach YD 87:11", "Permitted coagulant could not set the cheese alone; forbidden neveilah skin remains active Ma'amid (lo batel)"⟩
    | .safek =>
      if !hasSixtyFold milkVol rennetVol then
        .applies .maachalosAsuros .doraisa
          ⟨"Rema YD 87:11", "Fewer than 60x milk against forbidden rennet: Assur D'Oraisa regardless of Zeh V'Zeh Gorem"⟩
      else
        .needsPosek .maachalosAsuros (.assur .doraisa)
          "60x milk is present, but it is uncertain whether the permitted coagulant alone could set the cheese (Shach vs. Taz YD 87:11; Hefsed Merubah) — fail-safe D'Oraisa unless a Posek rules leniently."
          ⟨"Shach & Taz YD 87:11", "Open boundary on Zeh V'Zeh Gorem when permitted coagulant sufficiency is uncertain"⟩
  else
    match applyMaamidAndBitul true true false milkVol rennetVol .doraisa with
    | .mutar =>
      .notApplicable .maachalosAsuros ⟨"SA YD 87:11", "Zero forbidden rennet volume"⟩
    | .assur tier =>
      .applies .maachalosAsuros tier
        ⟨"SA YD 87:11", "Intrinsically forbidden sole Ma'amid (neveilah stomach skin) is never nullified even in 1000x"⟩

/-- Exact-volume evaluation of cheese rennet *b'dieved*, dispatching directly to
[`seif_87_10_saltedStomachMilkRennet`] and [`seif_87_11_stomachSkinRennet`]. -/
def evalSiman87CheeseRennetBdieved
    (rennet : CheeseRennet)
    (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) : ScopedVerdict :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush =>
    seif_87_10_saltedStomachMilkRennet false milkVol rennetVol
  | .stomachMilkSaltedLiquidTzalul =>
    seif_87_10_saltedStomachMilkRennet true milkVol rennetVol
  | .kosherStomachSkinOrHaKeivah =>
    seif_87_11_stomachSkinRennet false milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
  | .forbiddenStomachSkinNeveilah =>
    seif_87_11_stomachSkinRennet true milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient

/-! ## 8. Structural & Halachic Verification Theorems -/

/-- **Safety Theorem (Pork-in-Milk):** Eating pork cooked in kosher milk is ALWAYS
`ASSUR (D'Oraisa)` (YD 79:1), while *hana'ah* is `MUTAR` (SA YD 87:3). -/
theorem pork_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .maachalosAsuros
      ⟨"Vayikra 11 / SA YD 79:1", "Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat"⟩
    simp [evalBasicKashrus, evalMeatBasicKashrus, seif_79_1_nonKosherAndHumanFlesh, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMilkBasicKashrus,
            evalBasarBeChalavVerdict, intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul,
            classifyMeat, seif_87_3_classifyMeat, classifyMilk,
            resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, combineVerdicts,
            Ruling.combine, ScopedVerdict.floorRuling, mix]

/-- **Safety Theorem (Blood-in-Milk):** Eating beef blood cooked in kosher milk is
ALWAYS `ASSUR (D'Oraisa)` (YD 66:1), while *hana'ah* is `MUTAR` (SA YD 87:6). -/
theorem blood_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s1 s2 : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨.behemahTehorah s1 .blood, .liveAnimalMilk (.behemahTehorah s2) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .dam
      ⟨"Vayikra 17:10 / SA YD 66:1", "Blood of beast, wild animal, or bird is Assur D'Oraisa (Kares) to eat"⟩
    simp [evalBasicKashrus, evalMeatBasicKashrus, seif_66_1_animalBlood, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMilkBasicKashrus,
            evalBasarBeChalavVerdict, intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul,
            classifyMeat, seif_87_3_classifyMeat, seif_87_7_fetusAndNonFlesh, classifyMilk,
            resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin, combineVerdicts,
            Ruling.combine, ScopedVerdict.floorRuling, mix]

/-- **Rema 87:1 Universal Invariant:** Whenever eating a mixture is NOT *D'Oraisa*
*Basar B'Chalav*, deriving *hana'ah* from it is permitted. -/
theorem rema_87_1_non_doraisa_permitted_in_hanaah
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture)
    (st : MixtureState)
    (h_not_doraisa : intrinsicBasarBeChalav mix (.eat st) ≠ .assur .doraisa) :
    intrinsicBasarBeChalav mix (.benefit st) = .mutar := by
  unfold intrinsicBasarBeChalav seif_87_1_torahAndRabbinicBishul at *
  cases hm : classifyMeat mix.meat <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at *
  · cases st with
    | cold => rfl
    | cooked m =>
      cases m with
      | fire => exact False.elim (h_not_doraisa rfl)
      | smoked => rfl
      | hotSprings => rfl
  all_goals rfl

/-- **SA YD 87:2 Livestock & Mother's Milk Invariance:** -/
theorem seif_87_2_invariance
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s1 s2 s3 s4 : KosherLivestock)
    (heker : Bool) (ctx : RulingContext) (act : MixtureAction) :
    evalBasarBeChalavRuling ⟨.behemahTehorah s1 .flesh, .liveAnimalMilk (.behemahTehorah s3) true, heker, ctx⟩ act =
    evalBasarBeChalavRuling ⟨.behemahTehorah s2 .flesh, .liveAnimalMilk (.behemahTehorah s4) false, heker, ctx⟩ act := by
  cases ctx <;> cases act <;>
    simp [evalBasarBeChalavRuling, intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul,
          classifyMeat, seif_87_3_classifyMeat, seif_87_2_livestockSpecies, classifyMilk,
          resembledTorahDish, seif_87_4_humanAndTemeahMarisAyin]

/-- **SA 87:3, Rema 87:4 & Shach s.k. 7 Spectrum Check:**
Cooking beef in non-kosher milk *l'chatchila*: permitted by `[rambamRif, mechaber, tosafosRosh, shach]`,
forbidden only by `rema`; *b'dieved* all 5 permit; cooking poultry in non-kosher milk is permitted by all 5! -/
theorem seif_87_3_vs_rema_87_4_spectrum (s : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s .flesh, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .shach] ∧
    poskimWhoPermit ⟨.behemahTehorah s .flesh, .liveAnimalMilk .behemahTemeah false, false, .bdieved⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] ∧
    poskimWhoPermit ⟨.ofTahor .flesh, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] := by
  cases s <;> decide

/-- **Rema 87:3 & Shach s.k. 6 Almond Milk + SA 87:4 Human Milk Verification:**
1. Fire-cooked beef + almond milk WITHOUT almonds triggers *Mar'is Ayin* (both Rema & Shach).
2. Adding almonds (`hasHeker = true`) resolves almond-milk *Mar'is Ayin*.
3. **Cold** beef + almond milk WITHOUT almonds: **Rema = `MUTAR`** (Shach s.k. 6: only cooked beef is D'Oraisa!),
   **Shach = `ASSUR (D'Rabbanan)`** (*Yeish Mar'is Ayin b'Derabanan*)!
4. **Chicken** + almond milk WITHOUT almonds: **Rema = `MUTAR`**, **Shach = `ASSUR (D'Rabbanan)`**!
5. Cooking beef in human milk *l'chatchila* is STILL forbidden even with `hasHeker = true`! -/
theorem seif_87_3_and_4_maris_ayin_verified (s : KosherLivestock) :
    let beefAlmondNoHeker : FoodMixture := ⟨.behemahTehorah s .flesh, .pareveSubstitute, false, .lchatchila⟩
    let beefAlmondHeker   : FoodMixture := ⟨.behemahTehorah s .flesh, .pareveSubstitute, true, .lchatchila⟩
    let chickenAlmond     : FoodMixture := ⟨.ofTahor .flesh, .pareveSubstitute, false, .lchatchila⟩
    let beefHumanHeker    : FoodMixture := ⟨.behemahTehorah s .flesh, .liveAnimalMilk .human false, true, .lchatchila⟩
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.cook .fire)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.cook .fire)).ruling = .mutar ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat .cold)).ruling = .mutar ∧
    (evalFullPsakForPosek .shach beefAlmondNoHeker (.eat .cold)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema chickenAlmond (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .shach chickenAlmond (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefHumanHeker (.cook .fire)).ruling = .assur .derabanan := by
  cases s <;> decide

/-- **SA YD 87:5 Unfinished Egg Consistency:** -/
theorem seif_87_5_poultry_eggs_consistent (s : KosherLivestock) (mom : Bool) :
    let finishedEgg   : FoodMixture := ⟨.ofTahor .eggFinished, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    let unfinishedEgg : FoodMixture := ⟨.ofTahor .eggUnfinishedYolkOnly, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    (evalFullPsakForPosek .rema finishedEgg (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.cook .fire)).ruling = .mutar ∧
    requiresWaitBeforeDairy (.ofTahor .eggUnfinishedYolkOnly) = false ∧
    requiresWaitBeforeDairy (.ofTahor .flesh) = true := by
  cases s <;> cases mom <;> decide

/-- **SA & Rema YD 87:6 Male Animal Milk (*Chalav Zachar*) Machlokes:** -/
theorem seif_87_6_male_milk_machlokes (s1 s2 : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s1 .flesh, .maleAnimalMilk (.behemahTehorah s2), false, .bdieved⟩ (.eat (.cooked .fire)) =
      [.rema, .shach] := by
  cases s1 <;> cases s2 <;> decide

/-- **SA & Rema YD 87:9 Liquid vs. Curdled Stomach Milk Spectrum:** -/
theorem seif_87_9_stomach_milk_split (s : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s .flesh, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber] ∧
    poskimWhoPermit ⟨.behemahTehorah s .flesh, .stomachMilkKarush, false, .lchatchila⟩ (.eat (.cooked .fire)) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] := by
  cases s <;> decide

/-- **Zero-Volume Rennet Boundary Invariant (Fixes Audit #8):**
When `rennetVol = 0`, `evalSiman87CheeseRennetBdieved` ALWAYS returns `.mutar`
for EVERY rennet type, milk volume, permitted-coagulant flag, and epistemic state
(including `.vadaiFalse`!). -/
theorem rennet_zero_vol_always_mutar
    (rennet : CheeseRennet) (milkVol : Nat) (hasPerm : Bool) (ep : Epistemic) :
    (evalSiman87CheeseRennetBdieved rennet milkVol 0 hasPerm ep).floorRuling = .mutar := by
  cases rennet <;>
    simp [evalSiman87CheeseRennetBdieved, seif_87_10_saltedStomachMilkRennet,
          seif_87_11_stomachSkinRennet, hasSixtyFold, ScopedVerdict.floorRuling]

theorem seif_87_11_neveilah_maamid_1000x_still_assur (r : Nat) (h_pos : 0 < r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah (1000 * r) r false).floorRuling =
      .assur .doraisa := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold evalSiman87CheeseRennetBdieved seif_87_11_stomachSkinRennet
  simp only [h_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  rw [sole_assur_maamid_never_nullified (1000 * r) r h_pos .doraisa]
  rfl

theorem seif_87_11_zeh_vezeh_gorem_60x_permits (m r : Nat) (h_60 : m ≥ 60 * r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .vadaiTrue).floorRuling =
      .mutar := by
  unfold evalSiman87CheeseRennetBdieved seif_87_11_stomachSkinRennet
  by_cases h0 : r = 0
  · subst h0; simp [ScopedVerdict.floorRuling]
  · have h_ne : (r == 0) = false := by simp [h0]
    simp only [h_ne, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [zeh_vezeh_gorem_restores_bitul true true m r h_60 .doraisa]
    rfl

theorem seif_87_11_uncertain_sufficiency_with_60x_triggers_posek_boundary
    (m r : Nat) (h_pos : 0 < r) (h_60 : m ≥ 60 * r) :
    (combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]).isFullyFormal =
      false := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = true := by unfold hasSixtyFold; simp [h_60]
  simp [evalSiman87CheeseRennetBdieved, seif_87_11_stomachSkinRennet, h_ne, h_sf,
        combineVerdicts, PsakResult.isFullyFormal]

theorem seif_87_11_uncertain_sufficiency_below_60x_is_formally_doraisa
    (m r : Nat) (h_pos : 0 < r) (h_lt : m < 60 * r) :
    let res := combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]
    res.ruling = .assur .doraisa ∧ res.isFullyFormal = true := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = false := below_sixty_fold_fails_bitul m r h_pos h_lt
  simp [evalSiman87CheeseRennetBdieved, seif_87_11_stomachSkinRennet, h_ne, h_sf,
        combineVerdicts, PsakResult.isFullyFormal, ScopedVerdict.floorRuling, Ruling.combine]

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
Cold eating or cold *hana'ah* NEVER triggers a *Basar B'Chalav D'Oraisa* ruling. -/
theorem cold_mixture_never_basar_bechalav_doraisa
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (mix : FoodMixture) :
    evalBasarBeChalavRuling mix (.eat .cold) ≠ .assur .doraisa ∧
    evalBasarBeChalavRuling mix (.benefit .cold) ≠ .assur .doraisa := by
  have maris_not_dor :
      ∀ (r : Ruling) (hk he : Bool),
        applyMarisAyin .mutar (some r) hk he ≠ .assur .doraisa := by
    intro r hk he
    unfold applyMarisAyin
    cases r with
    | mutar => simp
    | assur t =>
      cases t <;> cases hk <;> cases he <;>
        cases ‹MarisAyinOnDerabananRule›.appliesOnDerabanan <;> simp
  constructor
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.eat .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | maris_ayin_rule r he _ _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.benefit .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | maris_ayin_rule r he _ _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma

/-- **Adversarial Safety Invariant (Rema YD 79:1 — Human Flesh in Milk):**
Eating human flesh in ANY liquid ALWAYS evaluates to `ASSUR (D'Oraisa)` under
`evalFullPsak`, across EVERY *shita* configuration. -/
theorem human_flesh_in_milk_eat_always_doraisa
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (liq : MilkSubstance) (heker : Bool)
    (ctx : RulingContext) (st : MixtureState) :
    let mix : FoodMixture := ⟨.human .flesh, liq, heker, ctx⟩
    (evalFullPsak mix (.eat st)).ruling = .assur .doraisa := by
  intro mix
  apply combineVerdicts_preserves_doraisa_floor _ (evalMeatBasicKashrus mix.meat (.eat st) true)
  · simp [evalBasicKashrus]
  · rfl

/-- **Rema YD 66:10 Verification (Human Blood in Kosher Milk Mixture — Fixes Audit #6):**
Human blood mixed into kosher cow milk does NOT forbid the mixture (`אינו אוסר תערובתו`). -/
theorem human_blood_in_kosher_milk_mixture_mutar
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    (s : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) (st : MixtureState) :
    let mix : FoodMixture := ⟨.human .blood, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsak mix (.eat st)).ruling = .mutar := by
  cases ctx <;>
    simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMilkBasicKashrus,
          seif_66_10_humanBlood, seif_81_1_nonKosherMilk, evalBasarBeChalavVerdict,
          intrinsicBasarBeChalav, seif_87_1_torahAndRabbinicBishul, classifyMeat,
          seif_87_3_classifyMeat, classifyMilk, resembledTorahDish,
          seif_87_4_humanAndTemeahMarisAyin, combineVerdicts, Ruling.combine,
          ScopedVerdict.floorRuling]

/-- **Siman 87 Dispute-Detection Verification:** -/
theorem evalResolution_detects_siman87_machlokos :
    (evalResolution ⟨.behemahTehorah .shor .flesh, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩ (.eat (.cooked .fire))).isKuliAlma = true ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeMaleAnimalMilk] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh, .rawWheyNesiuvai, false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeRawWhey] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeLiquidStomachMilk] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeMarisAyinOnTemeah] ∧
    (evalResolution ⟨.ofTahor .flesh, .pareveSubstitute, false, .lchatchila⟩ (.eat (.cooked .fire))).activeDisputes = [disputeMarisAyinOnDerabanan] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩ (.eat .cold)).activeDisputes = [disputeMarisAyinOnDerabanan] := by
  decide

end HalachaLib.YorehDeah.Siman87
