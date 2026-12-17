import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Spec.YorehDeah.Siman96

/-!
# `HalachaLib.Spec.YorehDeah.Siman103` — Shulchan Aruch Yoreh De'ah Siman 103 (Se'ifim 5–6)

Pure, human-auditable halachic specification for *Eino Ben Yomo* (*Nat Lifgam*, 24-hour rule),
Rema's 60× residue rule (SA & Rema YD 103:5), and *Davar Charif* rejuvenation in an *Eino Ben Yomo*
non-kosher utensil with exact 60× limits (SA YD 103:6 — Mechaber's own *hachra'ah* in Beis Yosef).

Structured strictly **1 se'if = 1 Lean namespace/function** (Rule 0) with verbatim Hebrew
*Shulchan Aruch* & *Rema* text directly above every se'if function:
- `Seif05`: `seif_103_5_einoBenYomo`
- `Seif06`: `seif_103_6_charifInEinoBenYomoTreif`, `classifyUtensilTransfer`

Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman103.lean`), and zero proofs (`Proofs/YorehDeah/Siman103.lean`).
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-! ### Se'if 103:5 — *Eino Ben Yomo* (*Nat Lifgam*) 24-Hour Rule & Rema's 60× Residue Rule -/
namespace Seif05

/-- Pure halachic outcome for *Eino Ben Yomo* (>24h utensil = *Nat Lifgam*, SA & Rema YD 103:5).
Separates *l'chatchila* cooking (`issurCookLchatchila`) from already-cooked food
(`issurAlreadyCookedClean` citing SA 103:5 vs. `issurAlreadyCookedDirtySixtyFold` citing Rema 103:5). -/
inductive EinoBenYomoOutcome where
  | issurCookLchatchila (iss : IssurId)
  | issurAlreadyCookedClean (iss : IssurId)
  | issurAlreadyCookedDirtySixtyFold (iss : IssurId)
  | pareveNoConflict
  | bbcCleanPermitted
  | bbcDirtySixtyFoldPermitted
  deriving DecidableEq, Repr

/-- Pure ruling tier of an `EinoBenYomoOutcome` (Rule A exhaustive). -/
def EinoBenYomoOutcome.floorRuling : EinoBenYomoOutcome → Ruling
  | .issurCookLchatchila _             => .assur .derabanan
  | .issurAlreadyCookedClean _         => .mutar
  | .issurAlreadyCookedDirtySixtyFold _ => .mutar
  | .pareveNoConflict                  => .mutar
  | .bbcCleanPermitted                 => .mutar
  | .bbcDirtySixtyFoldPermitted        => .mutar

/-- **SA & Rema YD 103:5 — *Eino Ben Yomo* (>24h Utensil = *Nat Lifgam*) & Rema's 60× Residue Rule:**

> **שולחן ערוך יורה דעה קג:ה:**
> "כל קדירה שאינה בת יומא חשיבה טעמה לפגם ואינה אוסרת ונקראת בת יומא כל זמן שלא שהתה
> מעת לעת אחר שנתבשל בה האיסור וכיון שעבר עליה מעת לעת אחר שנתבשל בה האיסור אינה נקראת
> בת יומא ואם בישל בה כשאינה בת יומא התבשיל מותר דהוי נותן טעם לפגם והוא שתהיה מודחת
> שלא יהא שומן על פניה שאם לא הדיחה אוסר..."
>
> **רמ"א יורה דעה קג:ה:**
> "הגה: ואם יש ס' נגד מה שדבוק עליו לכולי עלמא שרי מאחר דהקדירה אינה בת יומא והכי נהוג:"

Crucially, once food has **already been cooked** in a clean (or 60×-nullified residue)
*Eino Ben Yomo* non-kosher pot (`query = .eatAlreadyCookedFood _`), the food is **`MUTAR`**
(`התבשיל מותר`) — only cooking *l'chatchila* (`cookLchatchilaInPot`) is forbidden *D'Rabbanan*! -/
def seif_103_5_einoBenYomo
    (pot : Utensil)
    (query : UtensilQuery) : EinoBenYomoOutcome :=
  match pot.absorbed with
  | .nonKosherIssur iss =>
    match query with
    | .cookLchatchilaInPot => .issurCookLchatchila iss
    | .eatAlreadyCookedFood .lchatchila
    | .eatAlreadyCookedFood .bdieved =>
      if pot.hasActualResidueBein then
        .issurAlreadyCookedDirtySixtyFold iss
      else
        .issurAlreadyCookedClean iss
  | .pareve => .pareveNoConflict
  | .meat | .dairy =>
    if pot.hasActualResidueBein then
      .bbcDirtySixtyFoldPermitted
    else
      .bbcCleanPermitted

end Seif05

/-! ### Se'if 103:6 — *Davar Charif* in an *Eino Ben Yomo* Non-Kosher Utensil (Mechaber BY & Rema) -/
namespace Seif06

/-- Pure halachic outcome for *Davar Charif* in an *Eino Ben Yomo* non-kosher pot with exact 60× check
(SA YD 103:6, 98:4 & 99:5). -/
inductive CharifEinoBenYomoTreifOutcome where
  | sixtyFoldCookLchatchila (iss : IssurId)
  | sixtyFoldAlreadyCooked (iss : IssurId)
  | belowSixtyFold (iss : IssurId)
  deriving DecidableEq, Repr

/-- Pure ruling tier of a `CharifEinoBenYomoTreifOutcome` (Rule A exhaustive). -/
def CharifEinoBenYomoTreifOutcome.floorRuling : CharifEinoBenYomoTreifOutcome → Ruling
  | .sixtyFoldCookLchatchila _ => .assur .derabanan
  | .sixtyFoldAlreadyCooked _  => .mutar
  | .belowSixtyFold _          => .assur .doraisa

/-- **SA YD 103:6 — *Davar Charif* in an *Eino Ben Yomo* Non-Kosher Utensil:**

> **שולחן ערוך יורה דעה קג:ו:**
> "יש מי שאומר שאם שמו פלפלין בקדרה של איסור שאינה בת יומא הכל אסור דחורפיה משויא ליה
> לשבח (הכרעת עצמו בב"י):"

Note that this is the Mechaber's **own *hachra'ah*** in the Beis Yosef (stringent!).
When 60× exists against `(effectiveResidue + vols.absorbedPotVol)`, already-cooked food is
nullified (`sixtyFoldAlreadyCooked`), while cooking *l'chatchila* remains forbidden *D'Rabbanan*
(*gezeirah atu ben yomo* / *Ein Mevatlin*). Without 60×, it is `ASSUR D'Oraisa`. -/
def seif_103_6_charifInEinoBenYomoTreif
    (iss : IssurId)
    (query : UtensilQuery)
    (vols : UtensilCookingVols := {})
    (effectiveResidue : Nat := 0) : CharifEinoBenYomoTreifOutcome :=
  if hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) then
    match query with
    | .cookLchatchilaInPot => .sixtyFoldCookLchatchila iss
    | .eatAlreadyCookedFood .lchatchila
    | .eatAlreadyCookedFood .bdieved => .sixtyFoldAlreadyCooked iss
  else
    .belowSixtyFold iss

/-- Classify the `TransferredFlavor` absorbed from a non-pareve utensil (YD 95, 96:3, 103:5–6). -/
def classifyNonPareveTransfer
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (kind : FlavorKind) (benYomo hasResidue isCharif : Bool) : TransferredFlavor :=
  if hasResidue then
    .directResidue kind
  else if isCharif then
    Siman96.Seif03.seif_96_3_charifInUtensil kind benYomo
  else if benYomo then
    .secondDegreeNatBarNat kind
  else
    .lifgamStale kind

/-- Pure transfer classification of a pareve food (`isCharif`) cooked hot inside `pot : Utensil`
(Rule A exhaustive over `FlavorKind`). -/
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

end Seif06

export Seif05
  ( EinoBenYomoOutcome
    seif_103_5_einoBenYomo )

export Seif06
  ( CharifEinoBenYomoTreifOutcome
    seif_103_6_charifInEinoBenYomoTreif
    classifyNonPareveTransfer
    classifyUtensilTransfer )

end HalachaLib.YorehDeah.Siman103
