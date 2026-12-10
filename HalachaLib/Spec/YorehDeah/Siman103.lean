import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Spec.YorehDeah.Siman96

/-!
# `HalachaLib.Spec.YorehDeah.Siman103` — Shulchan Aruch Yoreh De'ah Siman 103 (Se'ifim 5–6)

Pure, human-auditable halachic specification for *Eino Ben Yomo* (*Nat Lifgam*, 24-hour rule)
and *Charif* rejuvenation of stale utensil *bliyos* (SA & Rema YD 103:5–6). Pure types and
Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman103.lean`), and zero proofs (`Proofs/YorehDeah/Siman103.lean`).
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-! ### Se'if 103:5–6 — *Eino Ben Yomo* (*Nat Lifgam*) 24-Hour Rule & *Charif* Rejuvenation
> **שולחן ערוך יורה דעה קג:ה:** כל קדירה שאינה בת יומא חשיבה טעמה לפגם ואינה אוסרת ונקראת בת יומא כל זמן שלא שהתה מעת לעת אחר שנתבשל בה האיסור וכיון שעבר עליה מעת לעת אחר שנתבשל בה האיסור אינה נקראת בת יומא ואם בישל בה כשאינה בת יומא התבשיל מותר דהוי נותן טעם לפגם והוא שתהיה מודחת שלא יהא שומן על פניה שאם לא הדיחה אוסר...
> **קג:ו:** יש מי שאומר שאם שמו פלפלין בקדרה של איסור שאינה בת יומא הכל אסור דחורפיה משויא ליה לשבח (הכרעת עצמו בב"י): -/
namespace Seif05_06

/-- Pure halachic outcome for stale *Nat Lifgam* flavor from an *Eino Ben Yomo* non-kosher utensil (SA YD 103:5). -/
inductive LifgamIssurOutcome where
  | bdieved (iss : IssurId)
  | lchatchila (iss : IssurId)
  deriving DecidableEq, Repr

/-- Classify the `TransferredFlavor` absorbed from a non-pareve utensil (YD 95, 96, 103:5–6). -/
def classifyNonPareveTransfer
    [charifRule : Siman96.CharifRejuvenatesEinoBenYomoRule]
    (kind : FlavorKind) (benYomo hasResidue isCharif : Bool) : TransferredFlavor :=
  if hasResidue then
    .directResidue kind
  else if benYomo then
    if isCharif then .fullDegreeFromCharif kind
    else .secondDegreeNatBarNat kind
  else if isCharif && charifRule.rejuvenatesStaleTaste then
    .fullDegreeFromCharif kind
  else
    .lifgamStale kind

/-- Step 1 of the utensil-transfer classification: Compute the `TransferredFlavor` absorbed by a
pareve food (`isCharif`) when cooked hot inside `pot : Utensil` (Rule A exhaustive over `FlavorKind`). -/
def classifyUtensilTransfer
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (pot : Utensil) (isCharif : Bool) : TransferredFlavor :=
  match pot.absorbed with
  | .pareve => .none
  | .meat =>
    classifyNonPareveTransfer .meat pot.benYomo pot.hasActualResidueBein isCharif
  | .dairy =>
    classifyNonPareveTransfer .dairy pot.benYomo pot.hasActualResidueBein isCharif
  | .nonKosherIssur iss =>
    classifyNonPareveTransfer (.nonKosherIssur iss) pot.benYomo pot.hasActualResidueBein isCharif

/-- Pure evaluation of stale *Nat Lifgam* flavor from an *Eino Ben Yomo* non-kosher utensil (SA YD 103:5). -/
def evalLifgamIssurOutcome (iss : IssurId) (ctx : RulingContext) : LifgamIssurOutcome :=
  match ctx with
  | .bdieved    => .bdieved iss
  | .lchatchila => .lchatchila iss

end Seif05_06

export Seif05_06
  ( LifgamIssurOutcome
    classifyNonPareveTransfer
    classifyUtensilTransfer
    evalLifgamIssurOutcome )

end HalachaLib.YorehDeah.Siman103
