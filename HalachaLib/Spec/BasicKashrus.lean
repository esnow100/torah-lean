import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.BasicKashrus` — Baseline *Ma'achalos Asuros* & *Dam* Specification (SA YD 66, 79, 81)

Pure, human-auditable halachic specification for intrinsic dietary prohibitions orthogonal to
*Basar B'Chalav* (SA YD 66:1, 9–10; 79:1; 81:1, 5, 7). Pure types and Rule A exhaustive rules
ONLY—zero strings, zero citation prose (`Text/BasicKashrus.lean`), and zero proofs
(`Proofs/BasicKashrus.lean`).
-/

namespace HalachaLib.Issurim

open HalachaLib

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* & *Dam* on a `MeatPortion` (SA YD 66, 79). -/
inductive MeatBasicOutcome where
  | cookOrBenefitNotApplicable
  | torahDam (tier : NormTier)           -- SA YD 66:1: mammal/game/poultry blood (Kares)
  | humanBloodMarisAyin (tier : NormTier) -- SA YD 66:10: separated human blood (*Mar'is Ayin*)
  | fishOrLocustBloodExcluded            -- SA YD 66:9: fish/locust blood excluded from Torah *Dam*
  | nonKosherFlesh (tier : NormTier)     -- SA YD 79:1: non-kosher animal flesh/parts (*Lav*)
  | humanFlesh (tier : NormTier)         -- SA YD 79:1 / Rambam MA 2:3: human flesh (*Issur Aseh*)
  | kosherSpeciesExcluded                -- SA YD 79: kosher species
  deriving DecidableEq, Repr

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81). -/
inductive MilkBasicOutcome where
  | cookOrBenefitNotApplicable
  | nonKosherMilk (tier : NormTier)      -- SA YD 81:1: non-kosher animal milk (*Lav*)
  | kosherMilkExcluded                   -- SA YD 81:5: kosher animal milk
  | humanMilkExcluded                    -- SA YD 81:7: expressed human milk
  | nonAnimalLiquidExcluded              -- SA YD 81: whey, stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA YD 66, 79, 81) -/

namespace Seif66_1_9_10
/-! ### Se'if 66:1, 9–10 — *Hilchos Dam* (Blood of Beast, Bird, Fish, Locust & Human)
> **שולחן ערוך יורה דעה סו:א:** דם בהמה חיה ועוף, בין טמאים בין טהורים, אסור. וכן דם שליל. אבל דם דגים וחגבים, מותר:
> **סו:ט:** דם דגים, אף על פי שהוא מותר, אם קבצו בכלי אסור משום מראית עין. לפיכך, אם ניכר שהוא מדגים, כגון שיש בו קשקשים, מותר:
> **סו:י:** דם אדם, אם פרש ממנו אסור משום מראית עין. לפיכך אם נשך הככר בשיניו ויצא דם משיניו על גבי הככר, צריך לגרדו. אבל שבין השיניים, מוצצו. -/

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`?
Applies to kosher/non-kosher mammals, wild game, and poultry; NOT fish, locusts, or humans. -/
def hasTorahBloodProhibition : AnimalKind → Bool
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor => true
  | .dagTahor | .chagavTahor | .human => false

/-- Pure eating evaluation for blood (`AnimalPart.blood`) across all `AnimalKind`s (Rule A exhaustive). -/
def evalBloodEating : AnimalKind → MeatBasicOutcome
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor => .torahDam .doraisa
  | .human => .humanBloodMarisAyin .derabanan
  | .dagTahor | .chagavTahor => .fishOrLocustBloodExcluded

/-- Pure *Mar'is Ayin* ruling for fish blood collected in a dish (SA YD 66:9).
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def evalFishBloodInDishRuling [MarisAyinOnDerabananRule] (hasScalesHeker : Bool) : Ruling :=
  applyMarisAyin .mutar (some (.assur .doraisa)) hasScalesHeker true
end Seif66_1_9_10

namespace Seif79_1
/-! ### Se'if 79:1 — Non-Kosher Animal & Human Flesh (*Ma'achalos Asuros*)
> **שולחן ערוך יורה דעה עט:א:** סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות... (בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג'...) -/

/-- Pure eating evaluation for non-blood meat/egg portions across all `AnimalKind`s (Rule A exhaustive). -/
def evalFleshEating : AnimalKind → MeatBasicOutcome
  | .behemahTemeah => .nonKosherFlesh .doraisa
  | .human => .humanFlesh .doraisa
  | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor => .kosherSpeciesExcluded
end Seif79_1

namespace Seif81_1_7
/-! ### Se'if 81:1, 5, 7 — Milk of Non-Kosher, Kosher & Human Sources (*Chalav*)
> **שולחן ערוך יורה דעה פא:א:** חלב בהמה וחיה טמאה או טריפה, וצירה, ומי רגליה -- אסורים כבשרה.
> **פא:ה:** מי רגלי בהמה וחיה הטהורים, וחלב ומי חלב שלהן -- מותר.
> **פא:ז:** חלב אשה מותר; והוא שפירש כגון שחלבתו לתוך כלי (או לתוך היד)... -/

/-- Pure eating evaluation for a `MilkSubstance` across all sources (Rule A exhaustive). -/
def evalMilkEating : MilkSubstance → MilkBasicOutcome
  | .liveAnimalMilk src _ | .deadAnimalMilk src | .maleAnimalMilk src =>
    match src with
    | .behemahTemeah => .nonKosherMilk .doraisa
    | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor => .kosherMilkExcluded
    | .human => .humanMilkExcluded
  | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
  | .stomachMilkKarush | .pareveSubstitute =>
    .nonAnimalLiquidExcluded
end Seif81_1_7

/-! ## Compose Layer — Pure Baseline Evaluators -/

export Seif66_1_9_10 (hasTorahBloodProhibition)

/-- Pure baseline *Ma'achalos Asuros* & *Dam* outcome on a `MeatPortion` (Rule A exhaustive). -/
def evalMeatBasicKashrusOutcome (m : MeatPortion) (act : MixtureAction) : MeatBasicOutcome :=
  match act with
  | .cook _ | .benefit _ => .cookOrBenefitNotApplicable
  | .eat _ =>
    match m.part with
    | .blood => Seif66_1_9_10.evalBloodEating m.kind
    | .flesh | .shalilFetus | .nonFleshStructural
    | .eggFinished | .eggUnfinishedYolkOnly | .eggUnlaid _ =>
      Seif79_1.evalFleshEating m.kind

/-- Pure baseline *Ma'achalos Asuros* outcome on a `MilkSubstance` (Rule A exhaustive). -/
def evalMilkBasicKashrusOutcome (liq : MilkSubstance) (act : MixtureAction) : MilkBasicOutcome :=
  match act with
  | .cook _ | .benefit _ => .cookOrBenefitNotApplicable
  | .eat _ => Seif81_1_7.evalMilkEating liq

end HalachaLib.Issurim
