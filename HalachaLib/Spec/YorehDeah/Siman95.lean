import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman95` — Shulchan Aruch Yoreh De'ah Siman 95 (Se'ifim 1–2)

Pure, human-auditable halachic specification for *Nosen Ta'am Bar Nosen Ta'am (Nat bar Nat)*
*d'Heteira* vs. *d'Issura* and direct tangible residue *b'ein* (SA & Rema YD 95:1–2).
Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string
literals, zero citation prose (`Text/YorehDeah/Siman95.lean`), and zero proofs
(`Proofs/YorehDeah/Siman95.lean`).
-/

namespace HalachaLib.YorehDeah.Siman95

open HalachaLib

/-! ### Se'if 95:1–2 — *Nat bar Nat d'Heteira* vs. *d'Issura* & Direct Residue *B'Ein*
> **שולחן ערוך יורה דעה צה:א:** דגים שנתבשלו או שנצלו בקדירה של בשר רחוצה יפה שאין שום שומן דבוק בה מותר לאכלם בכותח משום דהוי נותן טעם בר נותן טעם דהיתירא ואם לא היתה רחוצה יפה אם יש בממש שעל פני הקדירה יותר מאחד בששים בדגים אסור לאכלם בכותח:
> **צה:ב:** ביצה שנתבשלה במים בקדירה חולבת מותר לתת אותה בתוך התרנגולת אפילו לכתחלה...
> **הגה (רמ"א):** ויש מחמירים בצלייה ובישול לאסור נותן טעם בר נותן טעם... והמנהג לאסור לכתחילה ובדיעבד מותר בכל ענין... וכן אם היה הכלי שנתבשלו או נצלו בו לפגם שלא היה בן יומו נוהגין היתר לכתחילה לאכלן עם המין השני. וכל זה כשהמאכל אינו דבר חריף אבל אם היה דבר חריף כגון שבשלו דברים חריפים בכלי של בשר אפילו אינו בן יומו... אוסר אפילו בדיעבד... -/
namespace Seif01_02

/-- Dispute F (SA YD 95:1–2 Mechaber vs. Rema): Is *Nat bar Nat d'Heteira*
permitted *l'chatchila* to eat with the opposite food type?
- `true`  (Mechaber / Sefard): Permitted even *l'chatchila*.
- `false` (Rema / Ashkenaz): Forbidden *l'chatchila*, permitted *b'dieved*. -/
class NatBarNatLchatchilaRule where
  permitsLchatchila : Bool

/-- Pure halachic outcome for direct meat/dairy residue *b'ein* conflicting with companion food (SA YD 95:1 & 87:1). -/
inductive DirectResidueOutcome where
  | bbcCooked
  | bbcCold
  deriving DecidableEq, Repr

/-- Pure halachic outcome for conflicting *Nat bar Nat d'Heteira* (clean *Ben Yomo* meat/dairy pot, non-charif). -/
inductive SecondDegreeOutcome where
  | dheteiraBdieved
  | dheteiraMechaberLchatchila
  | dheteiraRemaLchatchila
  deriving DecidableEq, Repr

/-- Pure evaluation of direct meat/dairy residue *b'ein* conflicting with companion food (SA YD 95:1 & 87:1). -/
def evalDirectResidueBbcConflictOutcome (cookedWithCompanion : Bool) : DirectResidueOutcome :=
  if cookedWithCompanion then .bbcCooked else .bbcCold

/-- Pure evaluation of conflicting *Nat bar Nat d'Heteira* (clean *Ben Yomo* meat/dairy pot, non-charif). -/
def evalSecondDegreeConflictOutcome
    [natRule : NatBarNatLchatchilaRule] (ctx : RulingContext) : SecondDegreeOutcome :=
  match ctx with
  | .bdieved => .dheteiraBdieved
  | .lchatchila =>
    if natRule.permitsLchatchila then
      .dheteiraMechaberLchatchila
    else
      .dheteiraRemaLchatchila

end Seif01_02

export Seif01_02
  ( NatBarNatLchatchilaRule
    DirectResidueOutcome
    SecondDegreeOutcome
    evalDirectResidueBbcConflictOutcome
    evalSecondDegreeConflictOutcome )

end HalachaLib.YorehDeah.Siman95
