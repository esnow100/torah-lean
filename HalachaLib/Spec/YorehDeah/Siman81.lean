import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman81` — Shulchan Aruch Yoreh De'ah Siman 81 (*Chalav*, Se'ifim 1, 5, 7)

Pure, human-auditable halachic specification for baseline milk provenance prohibitions
over mammal-only `MilkSubstance` (`MammalKind` with orthogonal `ShechitaStatus`, SA YD 81:1, 5, 7).
Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman81.lean`), and zero proofs (`Proofs/YorehDeah/Siman81.lean`).
-/

namespace HalachaLib.YorehDeah.Siman81

open HalachaLib

/-- Pure halachic outcome for baseline *Ma'achalos Asuros* on a `MilkSubstance` (SA YD 81:1, 5, 7). -/
inductive MilkBasicOutcome where
  | cookOrBenefitNotApplicable
  | nonKosherMilk (tier : NormTier) -- SA YD 81:1: non-kosher or *treifah*/*neveilah* mammal milk (*Lav*)
  | kosherMilkExcluded              -- SA YD 81:5: healthy/kosher mammal milk
  | humanMilkExcluded               -- SA YD 81:7: expressed human milk
  | nonAnimalLiquidExcluded         -- SA YD 81:5: whey, stomach milk, pareve substitute
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA YD 81:1, 5, 7) -/

namespace Seif01

/-- **SA YD 81:1 — Milk of Non-Kosher or *Treifah*/*Neveilah* Mammal (*Ha'Yotzei Min Ha'Tamei Tamei*):**
> **שולחן ערוך יורה דעה פא:א:**
> "חלב בהמה וחיה טמאה או טריפה, וצירה, ומי רגליה -- אסורים כבשרה."

Pure evaluation of SA YD 81:1 over mammal-only `MammalKind` (Rule A exhaustive, zero wildcards). -/
def seif_81_1_nonKosherMilk (src : MammalKind) : MilkBasicOutcome :=
  match src with
  | .behemahTemeah => .nonKosherMilk .doraisa
  | .behemahTehorah sp st =>
    match sp, st with
    | .shor, .kosher | .seh, .kosher | .ez, .kosher => .kosherMilkExcluded
    | .shor, .neveilah | .seh, .neveilah | .ez, .neveilah
    | .shor, .treifah | .seh, .treifah | .ez, .treifah => .nonKosherMilk .doraisa
  | .chayahTehorah st =>
    match st with
    | .kosher => .kosherMilkExcluded
    | .neveilah | .treifah => .nonKosherMilk .doraisa
  | .human => .humanMilkExcluded

/-- Does SA YD 81:1 non-kosher or *treifah*/*neveilah* mammal milk prohibition apply? -/
def isNonKosherMilkSource (src : MammalKind) : Bool :=
  match seif_81_1_nonKosherMilk src with
  | .nonKosherMilk _ => true
  | .cookOrBenefitNotApplicable | .kosherMilkExcluded | .humanMilkExcluded
  | .nonAnimalLiquidExcluded => false

end Seif01

namespace Seif05

/-- **SA YD 81:5 — Milk & Whey of Kosher Mammals (*Chalav Behemah v'Chayah Tehorah*):**
> **שולחן ערוך יורה דעה פא:ה:**
> "מי רגלי בהמה וחיה הטהורים, וחלב ומי חלב שלהן -- מותר."

Does SA YD 81:5 kosher mammal milk permission apply to this `MammalKind`?
(Rule A exhaustive, zero wildcards). -/
def seif_81_5_kosherMilk (src : MammalKind) : Bool :=
  match src with
  | .behemahTehorah sp st =>
    match sp, st with
    | .shor, .kosher | .seh, .kosher | .ez, .kosher => true
    | .shor, .neveilah | .seh, .neveilah | .ez, .neveilah
    | .shor, .treifah | .seh, .treifah | .ez, .treifah => false
  | .chayahTehorah st =>
    match st with
    | .kosher => true
    | .neveilah | .treifah => false
  | .behemahTemeah | .human => false

/-- Alias for [`seif_81_5_kosherMilk`]. -/
abbrev isKosherMilkSource := seif_81_5_kosherMilk

end Seif05

namespace Seif07

/-- **SA YD 81:7 — Expressed Human Milk (*Chalav Ishah*):**
> **שולחן ערוך יורה דעה פא:ז:**
> "חלב אשה מותר; והוא שפירש כגון שחלבתו לתוך כלי (או לתוך היד)."

Does SA YD 81:7 expressed human milk rule apply to this `MammalKind`?
(Rule A exhaustive, zero wildcards). -/
def seif_81_7_humanMilk (src : MammalKind) : Bool :=
  match src with
  | .human => true
  | .behemahTehorah sp st =>
    match sp, st with
    | .shor, .kosher | .seh, .kosher | .ez, .kosher
    | .shor, .neveilah | .seh, .neveilah | .ez, .neveilah
    | .shor, .treifah | .seh, .treifah | .ez, .treifah => false
  | .chayahTehorah st =>
    match st with
    | .kosher | .neveilah | .treifah => false
  | .behemahTemeah => false

/-- Alias for [`seif_81_7_humanMilk`]. -/
abbrev isHumanMilkSource := seif_81_7_humanMilk

end Seif07

/-! ## Compose Layer — Pure Siman 81 Evaluators -/

export Seif01 (seif_81_1_nonKosherMilk isNonKosherMilkSource)
export Seif05 (seif_81_5_kosherMilk isKosherMilkSource)
export Seif07 (seif_81_7_humanMilk isHumanMilkSource)

/-- Pure eating evaluation for a mammal-only `MilkSubstance` (Rule A exhaustive, zero wildcards). -/
def evalMilkEating : MilkSubstance → MilkBasicOutcome
  | .liveAnimalMilk src true | .liveAnimalMilk src false
  | .deadAnimalMilk src | .maleAnimalMilk src =>
    Seif01.seif_81_1_nonKosherMilk src
  | .rawWheyNesiuvai | .boiledClearWheyWater | .stomachMilkTzalul
  | .stomachMilkKarush | .pareveSubstitute =>
    .nonAnimalLiquidExcluded

/-- Pure baseline *Ma'achalos Asuros* outcome on a `MilkSubstance` (Rule A exhaustive, zero wildcards). -/
def evalMilkBasicKashrusOutcome (liq : MilkSubstance) (act : MixtureAction) : MilkBasicOutcome :=
  match act with
  | .cook .fire | .cook .smoked | .cook .hotSprings
  | .benefit .cold | .benefit (.cooked .fire) | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) =>
    .cookOrBenefitNotApplicable
  | .eat .cold | .eat (.cooked .fire) | .eat (.cooked .smoked) | .eat (.cooked .hotSprings) =>
    evalMilkEating liq

end HalachaLib.YorehDeah.Siman81
