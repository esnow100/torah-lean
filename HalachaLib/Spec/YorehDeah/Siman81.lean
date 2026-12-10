import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman81` — Shulchan Aruch Yoreh De'ah Siman 81 (*Chalav*, Se'ifim 1, 5, 7)

Pure, human-auditable halachic specification for baseline milk provenance prohibitions
(SA YD 81:1, 5, 7). Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation
prose (`Text/YorehDeah/Siman81.lean`), and zero proofs (`Proofs/YorehDeah/Siman81.lean`).
-/

namespace HalachaLib.YorehDeah.Siman81

open HalachaLib

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81:1, 5, 7). -/
inductive MilkBasicOutcome where
  | cookOrBenefitNotApplicable
  | nonKosherMilk (tier : NormTier) -- SA YD 81:1: non-kosher animal milk (*Lav*)
  | kosherMilkExcluded              -- SA YD 81:5: kosher animal milk
  | humanMilkExcluded               -- SA YD 81:7: expressed human milk
  | nonAnimalLiquidExcluded         -- SA YD 81: whey, stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA YD 81:1, 5, 7) -/

/-! ### Se'if 81:1 — Milk of Non-Kosher Animal (*Chalav Behemah Temeah*)
> **שולחן ערוך יורה דעה פא:א:** חלב בהמה וחיה טמאה או טריפה, וצירה, ומי רגליה -- אסורים כבשרה. -/
namespace Seif01

/-- Does SA YD 81:1 non-kosher or *treifah*/*neveilah* animal milk prohibition apply? -/
def isNonKosherMilkSource (k : AnimalKind) (st : ShechitaStatus := .kosher) : Bool :=
  match k with
  | .behemahTemeah => true
  | .behemahTehorah _ | .chayahTehorah | .ofTahor =>
    match st with
    | .kosher => false
    | .neveilah | .treifah => true
  | .dagTahor | .chagavTahor | .human => false

end Seif01

/-! ### Se'if 81:5 — Milk & Whey of Kosher Animals (*Chalav Behemah Tehorah*)
> **שולחן ערוך יורה דעה פא:ה:** מי רגלי בהמה וחיה הטהורים, וחלב ומי חלב שלהן -- מותר. -/
namespace Seif05

/-- Does SA YD 81:5 kosher animal milk permission apply to this `(AnimalKind, ShechitaStatus)`? -/
def isKosherMilkSource (k : AnimalKind) (st : ShechitaStatus := .kosher) : Bool :=
  match k with
  | .dagTahor | .chagavTahor => true
  | .behemahTehorah _ | .chayahTehorah | .ofTahor =>
    match st with
    | .kosher => true
    | .neveilah | .treifah => false
  | .behemahTemeah | .human => false

end Seif05

/-! ### Se'if 81:7 — Expressed Human Milk (*Chalav Ishah*)
> **שולחן ערוך יורה דעה פא:ז:** חלב אשה מותר; והוא שפירש כגון שחלבתו לתוך כלי (או לתוך היד)... -/
namespace Seif07

/-- Does SA YD 81:7 expressed human milk rule apply to this `AnimalKind`? -/
def isHumanMilkSource : AnimalKind → Bool
  | .human => true
  | .behemahTehorah _ | .behemahTemeah | .chayahTehorah | .ofTahor
  | .dagTahor | .chagavTahor => false

end Seif07

/-! ## Compose Layer — Pure Siman 81 Evaluators -/

/-- Pure eating evaluation for a `MilkSubstance` across all sources and `ShechitaStatus`es (Rule A exhaustive). -/
def evalMilkEating : MilkSubstance → MilkBasicOutcome
  | .liveAnimalMilk src _ st | .deadAnimalMilk src st | .maleAnimalMilk src st =>
    match src with
    | .behemahTemeah => .nonKosherMilk .doraisa
    | .human         => .humanMilkExcluded
    | .dagTahor | .chagavTahor => .kosherMilkExcluded
    | .behemahTehorah _ | .chayahTehorah | .ofTahor =>
      match st with
      | .kosher => .kosherMilkExcluded
      | .neveilah | .treifah => .nonKosherMilk .doraisa
  | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
  | .stomachMilkKarush | .pareveSubstitute =>
    .nonAnimalLiquidExcluded

/-- Pure baseline *Ma'achalos Asuros* outcome on a `MilkSubstance` (Rule A exhaustive). -/
def evalMilkBasicKashrusOutcome (liq : MilkSubstance) (act : MixtureAction) : MilkBasicOutcome :=
  match act with
  | .cook _ | .benefit _ => .cookOrBenefitNotApplicable
  | .eat _ => evalMilkEating liq

end HalachaLib.YorehDeah.Siman81
