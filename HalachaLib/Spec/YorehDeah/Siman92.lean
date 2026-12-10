import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman92` — Shulchan Aruch Yoreh De'ah Siman 92 (Se'ifim 1–4)

Pure, human-auditable halachic specification for *Chatichah Na'asis Neveilah (Chanan)*,
stirring/covering (*gi'es* / *kis'ah*), and *She'ar Issurim* (SA & Rema YD 92:1–4).
Pure types, atomic *machlokes* typeclasses, and Rule A exhaustive rules ONLY—zero string
literals, zero citation prose (`Text/YorehDeah/Siman92.lean`), and zero proofs
(`Proofs/YorehDeah/Siman92.lean`).
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-- Category of the forbidden drop that landed on a piece of kosher meat (YD 92:4). -/
inductive DropIssurKind where
  | milkOnMeat          -- *Basar B'Chalav*: Chanan applies L'Kuli Alma (SA YD 92:1–4)
  | otherTorahIssur     -- *She'ar Issurim* (e.g. cheilev / neveilah fat): Machlokes Mechaber vs. Rema (92:4)
  deriving DecidableEq, Repr

def DropIssurKind.issurId : DropIssurKind → IssurId
  | .milkOnMeat      => .basarBeChalav
  | .otherTorahIssur => .maachalosAsuros

/-- A classic SA YD 92:1–4 kitchen accident:
A forbidden drop (`dropVol`) falls onto a kosher piece (`pieceVol`) sitting in a hot pot
whose remaining contents have volume `restOfPotVol`. -/
structure ChananDropScenario where
  dropKind : DropIssurKind
  dropVol : Nat
  pieceVol : Nat
  restOfPotVol : Nat
  stirredOrCovered : Bool
  hefsedMerubah : Bool := false
  deriving DecidableEq, Repr

/-- Pure halachic outcome for SA & Rema YD 92:1–4 *Chanan* drop evaluation (citations attached in `Text/`). -/
inductive ChananOutcome where
  | zeroDrop (iss : IssurId)
  | stirredCoveredOk (iss : IssurId)
  | stirredCoveredBelow60 (iss : IssurId)
  | pieceLocal60Ok (iss : IssurId)
  | hitPieceAssur (iss : IssurId)
  | chananBitulOk (iss : IssurId)
  | chananBbcDoraisa
  | mechaberShearIssurOk
  | belowDrop60WholePotDoraisa
  | belowDrop60RestOfPotDoraisa
  | remaChananShearIssurDerabanan
  | remaChananHefsedMerubahBoundary
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Module (SA & Rema YD 92:1–4) -/

/-! ### Se'if 92:1–4 — *Chatichah Na'asis Neveilah (Chanan)*, Stirring/Covering & *She'ar Issurim*
> **שולחן ערוך יורה דעה צב:ב:** נפל חלב לתוך קדירה של בשר... אם יש בחתיכה מטעימת חלב נאסרה אותה החתיכה (ולדידן דאין סומכין אגוי בעינן ששים בחתיכה ואם לאו כולה אסורה) ומשערים בכולה... במה דברים אמורים בשלא ניער הקדרה בתחילה כשנפל החלב אלא לבסוף ולא כיסה אבל אם ניער מתחילה ועד סוף או שכיסה משעת נפילה ועד סוף הכל מצטרף לבטל טעם החלב:
> **צב:ג:** כשנאסרה החתיכה מחמת החלב נעשית כל החתיכה איסור ואם בשלה עם אחרות צריך ששים לבטל כולה...
> **צב:ד:** לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים...
> **הגה (רמ"א):** ויש אומרים דאמרינן בכל האיסורים חתיכה נעשית נבילה (תוספות וסמ"ג וסמ"ק ומרדכי והאחרונים) וכן המנהג פשוט ואין לשנות... ויש לסמוך על זה בשאר אסורים לצורך הפסד גדול אבל לא בבשר בחלב. -/
namespace Seif01_04

/-- Dispute E (SA YD 92:4 Mechaber vs. Rema): Does *Chanan* apply to *She'ar Issurim*?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*.
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim* (*D'Rabbanan* per Shach YD 92:4). -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

/-- Whether *Chanan* applies to a given `DropIssurKind` under the active *shita*. -/
def chananAppliesForKind [chananRule : ChananOnOtherIssurimRule] : DropIssurKind → Bool
  | .milkOnMeat      => true
  | .otherTorahIssur => chananRule.appliesToOtherIssurim

/-- Effective forbidden volume that the **rest of the pot** must nullify (60×)
after a drop falls on a piece (SA & Rema YD 92:1–4). -/
def effectiveForbiddenVol
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Nat :=
  if sc.dropVol == 0 then
    0
  else if sc.stirredOrCovered then
    sc.dropVol
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    sc.dropVol
  else if chananAppliesForKind sc.dropKind then
    sc.pieceVol + sc.dropVol
  else
    sc.dropVol

/-- Pure evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalHitPieceOutcome (sc : ChananDropScenario) : ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .zeroDrop iss
  else if sc.stirredOrCovered then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .stirredCoveredOk iss
    else
      .stirredCoveredBelow60 iss
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .pieceLocal60Ok iss
  else
    .hitPieceAssur iss

/-- Pure evaluation of the **rest of the pot** (after removing the affected piece, if forbidden)
in a YD 92:1–4 *Chanan* drop scenario. -/
def evalRestOfPotOutcome
    [ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    .zeroDrop iss
  else if sc.stirredOrCovered then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .stirredCoveredOk iss
    else
      .stirredCoveredBelow60 iss
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    .pieceLocal60Ok iss
  else if !chananAppliesForKind sc.dropKind then
    if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
      .mechaberShearIssurOk
    else
      .belowDrop60WholePotDoraisa
  else
    let effForb := effectiveForbiddenVol sc
    if hasSixtyFold sc.restOfPotVol effForb then
      .chananBitulOk iss
    else
      match sc.dropKind with
      | .milkOnMeat => .chananBbcDoraisa
      | .otherTorahIssur =>
        if hasSixtyFold sc.restOfPotVol sc.dropVol then
          if sc.hefsedMerubah then
            .remaChananHefsedMerubahBoundary
          else
            .remaChananShearIssurDerabanan
        else
          .belowDrop60RestOfPotDoraisa

end Seif01_04

/-! ## Compose Layer — Pure *Chanan* Evaluators -/

export Seif01_04 (ChananOnOtherIssurimRule)

/-- Effective forbidden volume for the rest of the pot in a YD 92:1–4 *Chanan* drop scenario. -/
def effectiveForbiddenVolForPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : Nat :=
  Seif01_04.effectiveForbiddenVol sc

/-- Pure evaluation of the **hit piece itself** in a YD 92:1–4 drop scenario. -/
def evalChananHitPieceOutcome (sc : ChananDropScenario) : ChananOutcome :=
  Seif01_04.evalHitPieceOutcome sc

/-- Pure evaluation of the **rest of the pot** in a YD 92:1–4 *Chanan* drop scenario. -/
def evalChananRestOfPotOutcome
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ChananOutcome :=
  Seif01_04.evalRestOfPotOutcome sc

end HalachaLib.YorehDeah.Siman92
