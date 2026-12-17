import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Spec.YorehDeah.Siman95

/-!
# `HalachaLib.Spec.YorehDeah.Siman96` — Shulchan Aruch Yoreh De'ah Siman 96 (Se'ifim 1 & 3)

Pure, human-auditable halachic specification for *Davar Charif* (sharp/pungent food breaking
*Nat bar Nat* with 60× limits and rejuvenating stale *Eino Ben Yomo* *bliyos*, SA & Rema
YD 96:1 & 96:3).

Structured strictly **1 se'if = 1 Lean namespace/function** (Rule 0) with verbatim Hebrew
*Shulchan Aruch* & *Rema* text directly above every se'if function:
- `Seif01`: `CharifRejuvenatesEinoBenYomoRule`, `seif_96_1_charif`
- `Seif03`: `seif_96_3_charifInUtensil`

Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string
literals, zero citation prose (`Text/YorehDeah/Siman96.lean`), and zero proofs
(`Proofs/YorehDeah/Siman96.lean`).
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ### Se'if 96:1 — *Davar Charif* Breaking *Nat bar Nat*, 60× Nullification & *Eino Ben Yomo* Dispute -/
namespace Seif01

/-- Dispute G (SA YD 95:2, 96:1 & 103:6): Does a sharp/pungent food (*Davar Charif*,
e.g., onion, garlic, lemon, peppers) rejuvenate the stale absorbed taste of an
*Eino Ben Yomo* (>24h) utensil back to favorable taste (*l'shvach*)?
- `true`  (Mechaber SA 103:6 own *hachra'ah* in BY; Rema YD 95:2 & 96:1): Yes — *achulei m'chalyah l'shvach*!
- `false` (Lenient Rishonim / Poskim relying on *Eino Ben Yomo = Nat Lifgam* in non-knife cases): No. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

/-- Pure halachic outcome for a *Davar Charif* meat/dairy flavor conflict with exact 60× check
(SA YD 96:1 / Rema YD 95:2 / SA YD 103:6). -/
inductive CharifBbcOutcome where
  | sixtyFoldCookLchatchila (potBenYomo : Bool)
  | sixtyFoldRemaLchatchila
  | sixtyFoldPermittedLchatchila
  | sixtyFoldPermittedBdieved
  | benYomoCooked
  | benYomoCold
  | einoBenYomo
  deriving DecidableEq, Repr

/-- Pure ruling tier of a `CharifBbcOutcome` (Rule A exhaustive). -/
def CharifBbcOutcome.floorRuling : CharifBbcOutcome → Ruling
  | .sixtyFoldCookLchatchila _    => .assur .derabanan
  | .sixtyFoldRemaLchatchila      => .assur .derabanan
  | .sixtyFoldPermittedLchatchila => .mutar
  | .sixtyFoldPermittedBdieved    => .mutar
  | .benYomoCooked                => .assur .doraisa
  | .benYomoCold                  => .assur .derabanan
  | .einoBenYomo                  => .assur .derabanan

/-- **SA YD 96:1 & Rema YD 95:2 — *Davar Charif* (Sharp Food) in Meat/Dairy Utensil with 60× Limit:**

> **שולחן ערוך יורה דעה צו:א:**
> "צנון או סילקא שחתכם בסכין של בשר בן יומו או שאינו מקונח אסור לאכלם בחלב עד שיטול ממקום
> החתך כדי נטילת מקום שהוא כעובי אצבע או שיטעמנו ולא יהא בו טעם בשר שאז מותר בהדחה ויש אומרים
> דהוא הדין לאינו בן יומו והוא מקונח. ואם לא נטל מהם כדי נטילת מקום וגם לא טעמם ובשלם בחלב
> צריך ששים כנגד מה שנגע מהסכין בהם והוא הדין לחתכם בסכין של גוי:"
>
> **רמ"א יורה דעה צה:ב:**
> "וכל זה כשהמאכל אינו דבר חריף אבל אם היה דבר חריף כגון שבשלו דברים חריפים בכלי של בשר
> אפילו אינו בן יומו... אם אכלו בחלב אוסר אפילו בדיעבד עד דאיכא ששים נגד הבשר הבלוע בהם:"

Evaluates *Davar Charif* against `(effectiveResidue + vols.absorbedPotVol)`:
- With ≥ 60×: *l'chatchila* cooking in pot is `D'Rabbanan` (*Ein Mevatlin*); already-cooked *l'chatchila*
  in a *Ben Yomo* pot under Rema (`permitsLchatchila = false`) is `D'Rabbanan`; otherwise nullified (`MUTAR`).
- Without 60×: *Ben Yomo* cooked together → `D'Oraisa`; *Ben Yomo* cold or *Eino Ben Yomo* → `D'Rabbanan`. -/
def seif_96_1_charif
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool)
    (query : UtensilQuery)
    (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols := {})
    (effectiveResidue : Nat := 0) : CharifBbcOutcome :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot => .sixtyFoldCookLchatchila potBenYomo
    | .eatAlreadyCookedFood .lchatchila =>
      if potBenYomo && !natRule.permitsLchatchila then
        .sixtyFoldRemaLchatchila
      else
        .sixtyFoldPermittedLchatchila
    | .eatAlreadyCookedFood .bdieved => .sixtyFoldPermittedBdieved
  else if potBenYomo then
    if cookedWithCompanion then .benYomoCooked else .benYomoCold
  else
    .einoBenYomo

end Seif01

/-! ### Se'if 96:3 — *Davar Charif* in a Non-Knife Utensil (*Medochah* / Pot: *Ben Yomo* & *Eino Ben Yomo*) -/
namespace Seif03

/-- **SA & Rema YD 96:3 — *Davar Charif* Processed in a Non-Knife Utensil (*Ben Yomo* & *Eino Ben Yomo*):**

> **שולחן ערוך יורה דעה צו:ג:**
> "תבלין שנדוכו במדוכה של בשר בן יומו אסור לאכלם בחלב."
>
> **רמ"א יורה דעה צו:ג:**
> "הגה: ויש אומרים אפילו אינו בן יומו:"

Classifies the flavor transferred to a sharp/pungent food (`isCharif = true`) in a clean utensil:
- *Ben Yomo*: always `.fullDegreeFromCharif` (breaks *Nat bar Nat* *L'Kuli Alma*).
- *Eino Ben Yomo*: `.fullDegreeFromCharif` when `charifRule.rejuvenatesStaleTaste = true`
  (Mechaber BY SA 103:6 & Rema YD 95:2 / 96:1 / 96:3), else `.lifgamStale`. -/
def seif_96_3_charifInUtensil
    [charifRule : Seif01.CharifRejuvenatesEinoBenYomoRule]
    (kind : FlavorKind) (benYomo : Bool) : TransferredFlavor :=
  match kind with
  | .pareve => .none
  | .meat | .dairy | .nonKosherIssur _ =>
    if benYomo || charifRule.rejuvenatesStaleTaste then
      .fullDegreeFromCharif kind
    else
      .lifgamStale kind

end Seif03

export Seif01
  ( CharifRejuvenatesEinoBenYomoRule
    CharifBbcOutcome
    seif_96_1_charif )

export Seif03
  ( seif_96_3_charifInUtensil )

end HalachaLib.YorehDeah.Siman96
