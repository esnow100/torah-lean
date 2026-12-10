import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman66` — Shulchan Aruch Yoreh De'ah Siman 66 (*Hilchos Dam*, Se'ifim 1, 9, 10)

Pure, human-auditable halachic specification for blood eating prohibitions and fish-blood *Mar'is Ayin*
(SA YD 66:1, 9–10). Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman66.lean`), and zero proofs (`Proofs/YorehDeah/Siman66.lean`).
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

/-- Pure halachic outcome for eating blood (`AnimalPart.blood`, SA YD 66:1, 9–10). -/
inductive BloodEatingOutcome where
  | torahDam (tier : NormTier)            -- SA YD 66:1: mammal/game/poultry blood (*Kares*)
  | humanBloodMarisAyin (tier : NormTier) -- SA YD 66:10: separated human blood (*Mar'is Ayin*)
  | fishOrLocustBloodExcluded             -- SA YD 66:9: fish/locust blood excluded from Torah *Dam*
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA YD 66:1, 9, 10) -/

/-! ### Se'if 66:1 — Torah Blood Prohibition (*Dam Behemah, Chayah, v'Of*)
> **שולחן ערוך יורה דעה סו:א:** דם בהמה חיה ועוף, בין טמאים בין טהורים, אסור. וכן דם שליל. אבל דם דגים וחגבים, מותר: -/
namespace Seif01

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `AnimalKind`?
Applies to kosher/non-kosher mammals, wild game, and poultry; NOT fish, locusts, or humans. -/
def hasTorahBloodProhibition : AnimalKind → Bool
  | .behemahTehorah _ | .behemahTehorahNeveilah _ | .behemahTemeah | .chayahTehorah | .ofTahor => true
  | .dagTahor | .chagavTahor | .human => false

end Seif01

/-! ### Se'if 66:9 — Fish Blood Collected in a Dish (*Mar'is Ayin* & Scales *Heker*)
> **שולחן ערוך יורה דעה סו:ט:** דם דגים, אף על פי שהוא מותר, אם קבצו בכלי אסור משום מראית עין. לפיכך, אם ניכר שהוא מדגים, כגון שיש בו קשקשים, מותר: -/
namespace Seif09

/-- Does SA YD 66:1 / 66:9 exclude this species' blood from Torah *Dam*? -/
def isFishOrLocustBlood : AnimalKind → Bool
  | .dagTahor | .chagavTahor => true
  | .behemahTehorah _ | .behemahTehorahNeveilah _ | .behemahTemeah | .chayahTehorah | .ofTahor | .human => false

/-- Pure *Mar'is Ayin* ruling for fish blood collected in a dish (SA YD 66:9).
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def evalFishBloodInDishRuling [MarisAyinOnDerabananRule] (hasScalesHeker : Bool) : Ruling :=
  applyMarisAyin .mutar (some (.assur .doraisa)) hasScalesHeker true

end Seif09

/-! ### Se'if 66:10 — Separated Human Blood (*Mar'is Ayin*)
> **שולחן ערוך יורה דעה סו:י:** דם אדם, אם פרש ממנו אסור משום מראית עין. לפיכך אם נשך הככר בשיניו ויצא דם משיניו על גבי הככר, צריך לגרדו. אבל שבין השיניים, מוצצו. -/
namespace Seif10

/-- Does separated human blood *Mar'is Ayin* (SA YD 66:10) apply to this `AnimalKind`? -/
def isSeparatedHumanBlood : AnimalKind → Bool
  | .human => true
  | .behemahTehorah _ | .behemahTehorahNeveilah _ | .behemahTemeah | .chayahTehorah | .ofTahor
  | .dagTahor | .chagavTahor => false

end Seif10

/-! ## Compose Layer — Pure Siman 66 Evaluator -/

export Seif01 (hasTorahBloodProhibition)
export Seif09 (evalFishBloodInDishRuling)

/-- Pure eating evaluation for blood (`AnimalPart.blood`) across all `AnimalKind`s (Rule A exhaustive). -/
def evalBloodEating : AnimalKind → BloodEatingOutcome
  | .behemahTehorah _ | .behemahTehorahNeveilah _ | .behemahTemeah | .chayahTehorah | .ofTahor => .torahDam .doraisa
  | .human => .humanBloodMarisAyin .derabanan
  | .dagTahor | .chagavTahor => .fishOrLocustBloodExcluded

end HalachaLib.YorehDeah.Siman66
