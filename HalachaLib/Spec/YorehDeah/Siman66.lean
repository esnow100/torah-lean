import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman66` — Shulchan Aruch Yoreh De'ah Siman 66 (*Hilchos Dam*, Se'ifim 1, 9, 10)

Pure, human-auditable halachic specification for blood eating prohibitions, fish-blood *Mar'is Ayin*,
and separated vs. in-mixture human blood (SA & Rema YD 66:1, 9–10).
Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman66.lean`), and zero proofs (`Proofs/YorehDeah/Siman66.lean`).
-/

namespace HalachaLib.YorehDeah.Siman66

open HalachaLib

/-- Pure halachic outcome for eating blood under SA & Rema YD 66:1, 9–10. -/
inductive BloodEatingOutcome where
  | notBlood                                        -- Non-blood anatomical part (not governed by Hilchos Dam)
  | torahDam (tier : NormTier)                      -- SA YD 66:1: mammal/game/poultry blood (*Kares*)
  | fishOrLocustBloodExcluded                       -- SA YD 66:1 & 66:9: fish/locust blood excluded from Torah *Dam*
  | humanBloodStandaloneMarisAyin (tier : NormTier) -- SA YD 66:10: separated standalone human blood (*Mar'is Ayin*)
  | humanBloodInMixturePermitted                    -- Rema YD 66:10: human blood in mixture (*אינו אוסר תערובתו*)
  deriving DecidableEq, Repr

/-- Whether a `MeatPortion` represents a blood component across all species categories
(Rule A exhaustive, zero wildcards). -/
def isBloodPortion : MeatPortion → Bool
  | .behemahTehorah sp part st =>
    match sp, part, st with
    | .shor, .blood, .kosher | .shor, .blood, .neveilah | .shor, .blood, .treifah
    | .seh,  .blood, .kosher | .seh,  .blood, .neveilah | .seh,  .blood, .treifah
    | .ez,   .blood, .kosher | .ez,   .blood, .neveilah | .ez,   .blood, .treifah => true
    | .shor, .flesh, .kosher | .shor, .flesh, .neveilah | .shor, .flesh, .treifah
    | .seh,  .flesh, .kosher | .seh,  .flesh, .neveilah | .seh,  .flesh, .treifah
    | .ez,   .flesh, .kosher | .ez,   .flesh, .neveilah | .ez,   .flesh, .treifah
    | .shor, .shalilFetus, .kosher | .shor, .shalilFetus, .neveilah | .shor, .shalilFetus, .treifah
    | .seh,  .shalilFetus, .kosher | .seh,  .shalilFetus, .neveilah | .seh,  .shalilFetus, .treifah
    | .ez,   .shalilFetus, .kosher | .ez,   .shalilFetus, .neveilah | .ez,   .shalilFetus, .treifah
    | .shor, .nonFleshStructural, .kosher | .shor, .nonFleshStructural, .neveilah | .shor, .nonFleshStructural, .treifah
    | .seh,  .nonFleshStructural, .kosher | .seh,  .nonFleshStructural, .neveilah | .seh,  .nonFleshStructural, .treifah
    | .ez,   .nonFleshStructural, .kosher | .ez,   .nonFleshStructural, .neveilah | .ez,   .nonFleshStructural, .treifah => false
  | .behemahTemeah part =>
    match part with
    | .blood => true
    | .flesh | .shalilFetus | .nonFleshStructural => false
  | .chayahTehorah part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => true
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .shalilFetus, .kosher | .shalilFetus, .neveilah | .shalilFetus, .treifah
    | .nonFleshStructural, .kosher | .nonFleshStructural, .neveilah | .nonFleshStructural, .treifah => false
  | .ofTahor part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => true
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .eggFinished, .kosher | .eggFinished, .neveilah | .eggFinished, .treifah
    | .eggUnfinishedYolkOnly, .kosher | .eggUnfinishedYolkOnly, .neveilah | .eggUnfinishedYolkOnly, .treifah
    | .eggUnlaid _, .kosher | .eggUnlaid _, .neveilah | .eggUnlaid _, .treifah => false
  | .dagTahor part =>
    match part with
    | .blood => true
    | .flesh => false
  | .chagavTahor part =>
    match part with
    | .blood => true
    | .flesh => false
  | .human part =>
    match part with
    | .blood => true
    | .flesh => false

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 66:1, 9, 10) -/

namespace Seif01

/-- **SA YD 66:1 — Animal & Poultry Blood (*Dam Behemah, Chayah, v'Of*):**
> **שולחן ערוך יורה דעה סו:א:**
> "דם בהמה חיה ועוף, בין טמאים בין טהורים, אסור. וכן דם שליל. אבל דם דגים וחגבים, מותר:"

Pure evaluation of SA YD 66:1 across all species-typed `MeatPortion`s (Rule A exhaustive).
Applies to kosher/non-kosher mammals, wild game, and poultry regardless of `ShechitaStatus`;
excludes fish/locust blood (SA YD 66:1 & 66:9); human blood is delegated to SA & Rema YD 66:10. -/
def seif_66_1_animalBlood (m : MeatPortion) : BloodEatingOutcome :=
  match m with
  | .behemahTehorah sp part st =>
    match sp, part, st with
    | .shor, .blood, .kosher | .shor, .blood, .neveilah | .shor, .blood, .treifah
    | .seh,  .blood, .kosher | .seh,  .blood, .neveilah | .seh,  .blood, .treifah
    | .ez,   .blood, .kosher | .ez,   .blood, .neveilah | .ez,   .blood, .treifah =>
      .torahDam .doraisa
    | .shor, .flesh, .kosher | .shor, .flesh, .neveilah | .shor, .flesh, .treifah
    | .seh,  .flesh, .kosher | .seh,  .flesh, .neveilah | .seh,  .flesh, .treifah
    | .ez,   .flesh, .kosher | .ez,   .flesh, .neveilah | .ez,   .flesh, .treifah
    | .shor, .shalilFetus, .kosher | .shor, .shalilFetus, .neveilah | .shor, .shalilFetus, .treifah
    | .seh,  .shalilFetus, .kosher | .seh,  .shalilFetus, .neveilah | .seh,  .shalilFetus, .treifah
    | .ez,   .shalilFetus, .kosher | .ez,   .shalilFetus, .neveilah | .ez,   .shalilFetus, .treifah
    | .shor, .nonFleshStructural, .kosher | .shor, .nonFleshStructural, .neveilah | .shor, .nonFleshStructural, .treifah
    | .seh,  .nonFleshStructural, .kosher | .seh,  .nonFleshStructural, .neveilah | .seh,  .nonFleshStructural, .treifah
    | .ez,   .nonFleshStructural, .kosher | .ez,   .nonFleshStructural, .neveilah | .ez,   .nonFleshStructural, .treifah =>
      .notBlood
  | .behemahTemeah part =>
    match part with
    | .blood => .torahDam .doraisa
    | .flesh | .shalilFetus | .nonFleshStructural => .notBlood
  | .chayahTehorah part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => .torahDam .doraisa
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .shalilFetus, .kosher | .shalilFetus, .neveilah | .shalilFetus, .treifah
    | .nonFleshStructural, .kosher | .nonFleshStructural, .neveilah | .nonFleshStructural, .treifah =>
      .notBlood
  | .ofTahor part st =>
    match part, st with
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => .torahDam .doraisa
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .eggFinished, .kosher | .eggFinished, .neveilah | .eggFinished, .treifah
    | .eggUnfinishedYolkOnly, .kosher | .eggUnfinishedYolkOnly, .neveilah | .eggUnfinishedYolkOnly, .treifah
    | .eggUnlaid _, .kosher | .eggUnlaid _, .neveilah | .eggUnlaid _, .treifah =>
      .notBlood
  | .dagTahor part =>
    match part with
    | .blood => .fishOrLocustBloodExcluded
    | .flesh => .notBlood
  | .chagavTahor part =>
    match part with
    | .blood => .fishOrLocustBloodExcluded
    | .flesh => .notBlood
  | .human part =>
    match part with
    | .blood | .flesh => .notBlood

/-- Does Torah blood prohibition (*dam*, SA YD 66:1) apply to this `MeatPortion`?
True iff `m` is blood of kosher/non-kosher mammals, wild game, or poultry. -/
def hasTorahBloodProhibition (m : MeatPortion) : Bool :=
  match seif_66_1_animalBlood m with
  | .torahDam _ => true
  | .notBlood | .fishOrLocustBloodExcluded
  | .humanBloodStandaloneMarisAyin _ | .humanBloodInMixturePermitted => false

end Seif01

namespace Seif09

/-- **SA YD 66:9 — Fish Blood Collected in a Vessel (*Mar'is Ayin* & Scales *Heker*):**
> **שולחן ערוך יורה דעה סו:ט:**
> "דם דגים, אף על פי שהוא מותר, אם קבצו בכלי אסור משום מראית עין. לפיכך, אם ניכר שהוא מדגים, כגון שיש בו קשקשים, מותר:"

Pure *Mar'is Ayin* ruling for fish blood collected in a dish (SA YD 66:9).
Uses the exact same `applyMarisAyin` primitive from `HalachaLib.Core` as Rema YD 87:3. -/
def seif_66_9_fishBloodInDish [MarisAyinOnDerabananRule] (hasScalesHeker : Bool) : Ruling :=
  applyMarisAyin .mutar (some (.assur .doraisa)) hasScalesHeker true

/-- Alias for [`seif_66_9_fishBloodInDish`]. -/
abbrev evalFishBloodInDishRuling := @seif_66_9_fishBloodInDish

/-- Does SA YD 66:1 / 66:9 fish or locust blood exclusion apply to this `MeatPortion`? -/
def isFishOrLocustBlood (m : MeatPortion) : Bool :=
  match Seif01.seif_66_1_animalBlood m with
  | .fishOrLocustBloodExcluded => true
  | .notBlood | .torahDam _
  | .humanBloodStandaloneMarisAyin _ | .humanBloodInMixturePermitted => false

end Seif09

namespace Seif10

/-- **SA & Rema YD 66:10 — Human Blood (*Dam Adam*), Standalone vs. In a Mixture:**
> **שולחן ערוך יורה דעה סו:י:**
> "דם אדם, אם פרש ממנו אסור משום מראית עין. לפיכך אם נשך הככר בשיניו ויצא דם משיניו על גבי הככר, צריך לגרדו. אבל שבין השיניים, מוצצו."
> **הגה (רמ"א):**
> "וכל דם דגים ודם אדם, הואיל ומדינא שרי אינו אוסר תערובתו (מימוני פ"ו דמאכלות אסורות בשם רשב"א):"

When `isInMixture = false` (distinct separated human blood, e.g., on bread), *Mar'is Ayin* forbids it
*D'Rabbanan* (SA YD 66:10). When `isInMixture = true` (mixed into food or liquid), Rema YD 66:10
explicitly rules *אינו אוסר תערובתו* (does not forbid its mixture). -/
def seif_66_10_humanBlood (isInMixture : Bool) : BloodEatingOutcome :=
  if isInMixture then
    .humanBloodInMixturePermitted
  else
    .humanBloodStandaloneMarisAyin .derabanan

/-- Does this `MeatPortion` represent human blood (`MeatPortion.human .blood`, SA & Rema YD 66:10)?
(Rule A exhaustive, zero wildcards). -/
def isSeparatedHumanBlood : MeatPortion → Bool
  | .human part =>
    match part with
    | .blood => true
    | .flesh => false
  | .behemahTehorah sp part st =>
    match sp, part, st with
    | .shor, .flesh, .kosher | .shor, .flesh, .neveilah | .shor, .flesh, .treifah
    | .seh,  .flesh, .kosher | .seh,  .flesh, .neveilah | .seh,  .flesh, .treifah
    | .ez,   .flesh, .kosher | .ez,   .flesh, .neveilah | .ez,   .flesh, .treifah
    | .shor, .shalilFetus, .kosher | .shor, .shalilFetus, .neveilah | .shor, .shalilFetus, .treifah
    | .seh,  .shalilFetus, .kosher | .seh,  .shalilFetus, .neveilah | .seh,  .shalilFetus, .treifah
    | .ez,   .shalilFetus, .kosher | .ez,   .shalilFetus, .neveilah | .ez,   .shalilFetus, .treifah
    | .shor, .nonFleshStructural, .kosher | .shor, .nonFleshStructural, .neveilah | .shor, .nonFleshStructural, .treifah
    | .seh,  .nonFleshStructural, .kosher | .seh,  .nonFleshStructural, .neveilah | .seh,  .nonFleshStructural, .treifah
    | .ez,   .nonFleshStructural, .kosher | .ez,   .nonFleshStructural, .neveilah | .ez,   .nonFleshStructural, .treifah
    | .shor, .blood, .kosher | .shor, .blood, .neveilah | .shor, .blood, .treifah
    | .seh,  .blood, .kosher | .seh,  .blood, .neveilah | .seh,  .blood, .treifah
    | .ez,   .blood, .kosher | .ez,   .blood, .neveilah | .ez,   .blood, .treifah => false
  | .behemahTemeah part =>
    match part with
    | .flesh | .shalilFetus | .nonFleshStructural | .blood => false
  | .chayahTehorah part st =>
    match part, st with
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .shalilFetus, .kosher | .shalilFetus, .neveilah | .shalilFetus, .treifah
    | .nonFleshStructural, .kosher | .nonFleshStructural, .neveilah | .nonFleshStructural, .treifah
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah => false
  | .ofTahor part st =>
    match part, st with
    | .flesh, .kosher | .flesh, .neveilah | .flesh, .treifah
    | .blood, .kosher | .blood, .neveilah | .blood, .treifah
    | .eggFinished, .kosher | .eggFinished, .neveilah | .eggFinished, .treifah
    | .eggUnfinishedYolkOnly, .kosher | .eggUnfinishedYolkOnly, .neveilah | .eggUnfinishedYolkOnly, .treifah
    | .eggUnlaid _, .kosher | .eggUnlaid _, .neveilah | .eggUnlaid _, .treifah => false
  | .dagTahor part =>
    match part with
    | .flesh | .blood => false
  | .chagavTahor part =>
    match part with
    | .flesh | .blood => false

end Seif10

/-! ## Compose Layer — Pure Siman 66 Evaluator -/

export Seif01 (seif_66_1_animalBlood hasTorahBloodProhibition)
export Seif09 (seif_66_9_fishBloodInDish evalFishBloodInDishRuling isFishOrLocustBlood)
export Seif10 (seif_66_10_humanBlood isSeparatedHumanBlood)

/-- Pure eating evaluation for blood across all species-typed `MeatPortion`s (Rule A exhaustive).
- `isInMixture = false` (default): standalone separated human blood is `humanBloodStandaloneMarisAyin .derabanan` (SA YD 66:10).
- `isInMixture = true`: human blood inside a food/liquid mixture is `humanBloodInMixturePermitted` (Rema YD 66:10, *אינו אוסר תערובתו*). -/
def evalBloodEating (m : MeatPortion) (isInMixture : Bool := false) : BloodEatingOutcome :=
  if isSeparatedHumanBlood m then
    seif_66_10_humanBlood isInMixture
  else
    seif_66_1_animalBlood m

end HalachaLib.YorehDeah.Siman66
