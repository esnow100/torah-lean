import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman96` — Shulchan Aruch Yoreh De'ah Siman 96 (Se'ifim 1–4)

Pure, human-auditable halachic specification for *Davar Charif* (sharp/pungent food breaking
*Nat bar Nat* and rejuvenating stale *Eino Ben Yomo* *bliyos*, SA & Rema YD 96:1–4). Pure
types, atomic *machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string literals,
zero citation prose (`Text/YorehDeah/Siman96.lean`), and zero proofs
(`Proofs/YorehDeah/Siman96.lean`).
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ### Se'if 96:1–4 — *Davar Charif* (Sharp/Pungent Food Breaking *Nat bar Nat* & Rejuvenating *Eino Ben Yomo*)
> **שולחן ערוך יורה דעה צו:א:** צנון או סילקא שחתכם בסכין של בשר בן יומו או שאינו מקונח אסור לאכלם בחלב... ויש אומרים דהוא הדין לאינו בן יומו והוא מקונח...
> **צו:ג:** תבלין שנדוכו במדוכה של בשר בן יומו אסור לאכלם בחלב. (ויש אומרים אפילו אינו בן יומו): -/
namespace Seif01_04

/-- Dispute G (SA YD 96 & 103:6): Does a sharp/pungent food (*Davar Charif*) rejuvenate
the stale absorbed taste of an *Eino Ben Yomo* (>24h) utensil back to full favorable taste?
- `true`  (Rema / Ashkenaz): Yes — *achulei m'chalyah l'shvach*.
- `false` (Mechaber / Sefard): No — *Eino Ben Yomo* remains *Nat Lifgam*. -/
class CharifRejuvenatesEinoBenYomoRule where
  rejuvenatesStaleTaste : Bool

/-- Pure halachic outcome for a *Davar Charif* meat/dairy flavor conflict (Rema YD 95:2 / YD 96:4 / YD 103:6). -/
inductive CharifBbcOutcome where
  | benYomoCooked
  | benYomoCold
  | einoBenYomo
  deriving DecidableEq, Repr

/-- Pure ruling tier of a `CharifBbcOutcome` (Rule A exhaustive). -/
def CharifBbcOutcome.floorRuling : CharifBbcOutcome → Ruling
  | .benYomoCooked => .assur .doraisa
  | .benYomoCold   => .assur .derabanan
  | .einoBenYomo   => .assur .derabanan

/-- Pure evaluation of a *Davar Charif* meat/dairy flavor conflict (Rema YD 95:2 / YD 96:4 / YD 103:6). -/
def evalCharifMeatDairyConflictOutcome (benYomo cookedWithCompanion : Bool) : CharifBbcOutcome :=
  if benYomo then
    if cookedWithCompanion then .benYomoCooked else .benYomoCold
  else
    .einoBenYomo

end Seif01_04

export Seif01_04
  ( CharifRejuvenatesEinoBenYomoRule
    CharifBbcOutcome
    evalCharifMeatDairyConflictOutcome )

end HalachaLib.YorehDeah.Siman96
