import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman92` — Shulchan Aruch Yoreh De'ah Siman 92 (Se'ifim 2 & 4)

Pure, human-auditable halachic specification for *Chatichah Na'asis Neveilah (Chanan)*,
3-state stirring/covering (*ni'er v'chisah m'techilah*, *ni'er l'achar she'hischamem*,
*lo ni'er klal*), and *She'ar Issurim* (*davuk* / out-of-gravy & *Hefsed Merubah*):
- **Se'if 92:2** (`Seif02`): Local 60× nullification, initial stirring/covering, and Rema's
  never-stirred rule (`seif_92_2_hitPiecePreChanan`, `seif_92_2_restOfPotPreChanan`).
- **Se'if 92:4** (`Seif04`): Mechaber vs. Rema *Chanan b'She'ar Issurim* (`ChananOnOtherIssurimRule`,
  `seif_92_4_chananApplies`, `seif_92_4_hitPieceStirredLater`, `seif_92_4_restOfPotStirredLater`).

Pure types, atomic *machlokes* typeclass, and Rule A exhaustive rules ONLY—zero string literals,
zero citation prose (`Text/YorehDeah/Siman92.lean`), and zero proofs (`Proofs/YorehDeah/Siman92.lean`).
-/

namespace HalachaLib.YorehDeah.Siman92

open HalachaLib

/-- Category of the forbidden drop that landed on a piece of kosher meat (SA YD 92:4). -/
inductive DropIssurKind where
  | milkOnMeat      -- *Basar B'Chalav*: Chanan applies L'Kuli Alma (SA YD 92:1–4)
  | otherTorahIssur -- *She'ar Issurim* (e.g. cheilev / neveilah fat): Machlokes Mechaber vs. Rema (92:4)
  deriving DecidableEq, Repr

/-- Canonical `IssurId` corresponding to a `DropIssurKind` (Rule A exhaustive). -/
def DropIssurKind.issurId : DropIssurKind → IssurId
  | .milkOnMeat      => .basarBeChalav
  | .otherTorahIssur => .maachalosAsuros

/-- A classic SA & Rema YD 92:2–4 kitchen drop scenario:
- `stirring`: exact 3-state stirring/covering history (SA & Rema 92:2).
- `isDavukOrFullyOutOfGravy`: per Rema YD 92:4 (*"ודוקא אם האיסור דבוק בחתיכת היתר
  או שהחתיכה כולה חוץ לרוטב"*), required for *Chanan b'She'ar Issurim* on the rest of the pot.
- `hefsedMerubah`: substantial financial loss (relevant to Rema 92:4 *Posek* boundary). -/
structure ChananDropScenario where
  dropKind                 : DropIssurKind
  dropVol                  : Nat
  pieceVol                 : Nat
  restOfPotVol             : Nat
  stirring                 : StirringState
  isDavukOrFullyOutOfGravy : Bool := true
  hefsedMerubah            : Bool := false
  deriving DecidableEq, Repr

/-- Pure halachic outcome for SA & Rema YD 92:2–4 *Chanan* evaluation (citations attached in `Text/`). -/
inductive ChananOutcome where
  | zeroDrop (iss : IssurId)
  | pieceLocal60Ok (iss : IssurId)
  | stirredInitiallyOk (iss : IssurId)
  | stirredInitiallyBelow60 (iss : IssurId)
  | neverStirredHitPieceDoraisa (iss : IssurId)
  | neverStirredRestOk (iss : IssurId)
  | neverStirredRestBelow60 (iss : IssurId)
  | stirredLaterBbcHitPieceDoraisa
  | chananBitulOk (iss : IssurId)
  | chananBbcDoraisa
  | mechaberShearIssurRestOk
  | mechaberShearIssurHitPieceOk
  | remaNonDavukRestOk
  | remaChananHitPieceDerabanan
  | remaNonDavukHitPieceDerabanan
  | belowDrop60WholePotDoraisa
  | belowDrop60RestOfPotDoraisa
  | remaChananShearIssurDerabanan
  | remaChananHefsedMerubahBoundary
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Modules (SA & Rema YD 92:2 & 92:4) -/

namespace Seif02

/-- **SA & Rema YD 92:2 — Pre-*Chanan* Hit-Piece Evaluation (Local 60× & 3-State Stirring):**
> **שולחן ערוך יורה דעה צב:ב:**
> "נפל חלב לתוך קדירה של בשר... בעינן ששים בחתיכה ואם לאו כולה אסורה... במה דברים אמורים בשלא ניער הקדרה בתחילה כשנפל החלב אלא לבסוף ולא כיסה אבל אם ניער מתחילה ועד סוף או שכיסה משעת נפילה ועד סוף הכל מצטרף לבטל טעם החלב:"
> **הגה (רמ"א צב:ב):**
> "וכן אם לא ניער כלל לא בתחילה ולא בסוף ולא כיסה כלל אם יש ששים בקדירה נגד טיפת חלב שנפל אינו אסור רק החתיכה לבד ושאר הקדירה מותר:"

Returns `some out` when YD 92:2 resolves the hit piece directly (`dropVol = 0`, local 60×,
`stirredOrCoveredInitially`, or `neverStirredOrCovered`), and `none` when `stirredLaterOnly`
defers to Se'if 92:3–4 *Chanan*. Rule A exhaustive over `StirringState`. -/
def seif_92_2_hitPiecePreChanan (sc : ChananDropScenario) : Option ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    some (.zeroDrop iss)
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    some (.pieceLocal60Ok iss)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially =>
      if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
        some (.stirredInitiallyOk iss)
      else
        some (.stirredInitiallyBelow60 iss)
    | .neverStirredOrCovered =>
      some (.neverStirredHitPieceDoraisa iss)
    | .stirredLaterOnly =>
      none

/-- **SA & Rema YD 92:2 — Pre-*Chanan* Rest-of-Pot Evaluation (Local 60× & 3-State Stirring):**
> **שולחן ערוך יורה דעה צב:ב:**
> "נפל חלב לתוך קדירה של בשר... בעינן ששים בחתיכה ואם לאו כולה אסורה... במה דברים אמורים בשלא ניער הקדרה בתחילה כשנפל החלב אלא לבסוף ולא כיסה אבל אם ניער מתחילה ועד סוף או שכיסה משעת נפילה ועד סוף הכל מצטרף לבטל טעם החלב:"
> **הגה (רמ"א צב:ב):**
> "וכן אם לא ניער כלל לא בתחילה ולא בסוף ולא כיסה כלל אם יש ששים בקדירה נגד טיפת חלב שנפל אינו אסור רק החתיכה לבד ושאר הקדירה מותר:"

Returns `some out` when YD 92:2 resolves the rest of the pot directly (`dropVol = 0`, local 60×,
`stirredOrCoveredInitially`, or Rema's `neverStirredOrCovered` checking `restOfPotVol` vs `dropVol`),
and `none` when `stirredLaterOnly` defers to Se'if 92:3–4 *Chanan*. Rule A exhaustive over `StirringState`. -/
def seif_92_2_restOfPotPreChanan (sc : ChananDropScenario) : Option ChananOutcome :=
  let iss := sc.dropKind.issurId
  if sc.dropVol == 0 then
    some (.zeroDrop iss)
  else if hasSixtyFold sc.pieceVol sc.dropVol then
    some (.pieceLocal60Ok iss)
  else
    match sc.stirring with
    | .stirredOrCoveredInitially =>
      if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
        some (.stirredInitiallyOk iss)
      else
        some (.stirredInitiallyBelow60 iss)
    | .neverStirredOrCovered =>
      if hasSixtyFold sc.restOfPotVol sc.dropVol then
        some (.neverStirredRestOk iss)
      else
        some (.neverStirredRestBelow60 iss)
    | .stirredLaterOnly =>
      none

end Seif02

namespace Seif04

/-- Dispute E (SA & Rema YD 92:4): Does *Chatichah Na'asis Neveilah (Chanan)* apply to *She'ar Issurim*?
- `false` (Mechaber / Sefard): *Chanan* applies ONLY to *Basar B'Chalav*; with 60× against the drop,
  *"אפילו חתיכה עצמה חוזרת להיות מותרת"*.
- `true`  (Rema / Ashkenaz): *Chanan* applies to ALL *issurim* (*D'Rabbanan* per Shach YD 92:4)
  when the *issur* is *davuk* OR the piece is fully out of the gravy (and forbids the hit piece
  itself even when partly in gravy). -/
class ChananOnOtherIssurimRule where
  appliesToOtherIssurim : Bool

/-- **SA & Rema YD 92:4 — Does *Chanan* Apply to This `stirredLaterOnly` Drop?**
> **שולחן ערוך יורה דעה צב:ד:**
> "לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים כגון כזית חלב שנבלע בחתיכה ואין בה ששים לבטלו ונאסרה ואחר כך בישלה עם אחרות אין צריך אלא ששים כדי כזית חלב ואז אפילו חתיכה עצמה חוזרת להיות מותרת:"
> **הגה (רמ"א צב:ד):**
> "ויש אומרים דאמרינן בכל האיסורים חתיכה נעשית נבילה... ודוקא אם האיסור דבוק בחתיכת היתר או שהחתיכה כולה חוץ לרוטב ונפל עליה איסור אבל אם מקצת החתיכה תוך הרוטב ואין האיסור דבוק בו לא אמרינן חתיכה נעשית נבילה ומצטרף כל הקדירה לבטל האיסור ומכל מקום יש להחמיר לאסור אותה חתיכה... וכל זה בשאר איסורים אבל בבשר בחלב אף על פי שאין האיסור דבוק ומקצת החתיכה תוך הרוטב אמרינן חתיכה נעשית נבילה."

Rule A exhaustive over `DropIssurKind`. -/
def seif_92_4_chananApplies
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : Bool :=
  match sc.dropKind with
  | .milkOnMeat      => true
  | .otherTorahIssur => chananRule.appliesToOtherIssurim && sc.isDavukOrFullyOutOfGravy

/-- **SA & Rema YD 92:3–4 — Hit-Piece Ruling Under `stirredLaterOnly` (`dropVol > 0`, `pieceVol < 60 * dropVol`):**
> **שולחן ערוך יורה דעה צב:ג:**
> "כשנאסרה החתיכה מחמת החלב נעשית כל החתיכה איסור ואם בשלה עם אחרות צריך ששים לבטל כולה..."
> **שולחן ערוך יורה דעה צב:ד:**
> "לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים... אין צריך אלא ששים כדי כזית חלב ואז אפילו חתיכה עצמה חוזרת להיות מותרת:"
> **הגה (רמ"א צב:ד):**
> "...אבל אם מקצת החתיכה תוך הרוטב ואין האיסור דבוק בו לא אמרינן חתיכה נעשית נבילה ומצטרף כל הקדירה לבטל האיסור ומכל מקום יש להחמיר לאסור אותה חתיכה..."

Rule A exhaustive over `DropIssurKind`. -/
def seif_92_4_hitPieceStirredLater
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ChananOutcome :=
  match sc.dropKind with
  | .milkOnMeat => .stirredLaterBbcHitPieceDoraisa
  | .otherTorahIssur =>
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    if !hasSixtyFold totalPerm sc.dropVol then
      .belowDrop60WholePotDoraisa
    else if !chananRule.appliesToOtherIssurim then
      .mechaberShearIssurHitPieceOk
    else if sc.isDavukOrFullyOutOfGravy then
      .remaChananHitPieceDerabanan
    else
      .remaNonDavukHitPieceDerabanan

/-- **SA & Rema YD 92:3–4 — Rest-of-Pot Ruling Under `stirredLaterOnly` (`dropVol > 0`, `pieceVol < 60 * dropVol`):**
> **שולחן ערוך יורה דעה צב:ג:**
> "כשנאסרה החתיכה מחמת החלב נעשית כל החתיכה איסור ואם בשלה עם אחרות צריך ששים לבטל כולה..."
> **שולחן ערוך יורה דעה צב:ד:**
> "לא אמרו חתיכה עצמה נעשית נבילה אלא בבשר בחלב אבל לא בשאר איסורים..."
> **הגה (רמ"א צב:ד):**
> "ויש אומרים דאמרינן בכל האיסורים חתיכה נעשית נבילה... ודוקא אם האיסור דבוק בחתיכת היתר או שהחתיכה כולה חוץ לרוטב... ויש לסמוך על זה בשאר אסורים לצורך הפסד גדול אבל לא בבשר בחלב."

Rule A exhaustive over `DropIssurKind`. -/
def seif_92_4_restOfPotStirredLater
    [chananRule : ChananOnOtherIssurimRule]
    (sc : ChananDropScenario) : ChananOutcome :=
  let iss := sc.dropKind.issurId
  if !seif_92_4_chananApplies sc then
    let totalPerm := sc.pieceVol + sc.restOfPotVol
    if hasSixtyFold totalPerm sc.dropVol then
      if chananRule.appliesToOtherIssurim then
        .remaNonDavukRestOk
      else
        .mechaberShearIssurRestOk
    else
      .belowDrop60WholePotDoraisa
  else
    let effForb := sc.pieceVol + sc.dropVol
    if hasSixtyFold sc.restOfPotVol effForb then
      .chananBitulOk iss
    else
      match sc.dropKind with
      | .milkOnMeat => .chananBbcDoraisa
      | .otherTorahIssur =>
        if hasSixtyFold (sc.pieceVol + sc.restOfPotVol) sc.dropVol then
          if sc.hefsedMerubah then
            .remaChananHefsedMerubahBoundary
          else
            .remaChananShearIssurDerabanan
        else
          .belowDrop60RestOfPotDoraisa

end Seif04

/-! ## Compose Layer — Pure *Chanan* Evaluators (Composing Se'if 92:2 & Se'if 92:4) -/

export Seif04 (ChananOnOtherIssurimRule seif_92_4_chananApplies)

/-- Effective forbidden volume that the **rest of the pot** must nullify (60×)
in a YD 92:2–4 scenario (Rule A exhaustive over `StirringState`). -/
def effectiveForbiddenVolForPot
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : Nat :=
  if sc.dropVol == 0 then
    0
  else
    match sc.stirring with
    | .stirredOrCoveredInitially => sc.dropVol
    | .neverStirredOrCovered     => sc.dropVol
    | .stirredLaterOnly =>
      if hasSixtyFold sc.pieceVol sc.dropVol then
        sc.dropVol
      else if Seif04.seif_92_4_chananApplies sc then
        sc.pieceVol + sc.dropVol
      else
        sc.dropVol

/-- Pure evaluation of the **hit piece itself** in a YD 92:2–4 drop scenario
(parameterized on `ChananOnOtherIssurimRule` per SA & Rema YD 92:4). -/
def evalChananHitPieceOutcome
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ChananOutcome :=
  match Seif02.seif_92_2_hitPiecePreChanan sc with
  | some out => out
  | none     => Seif04.seif_92_4_hitPieceStirredLater sc

/-- Pure evaluation of the **rest of the pot** in a YD 92:2–4 *Chanan* drop scenario. -/
def evalChananRestOfPotOutcome
    [ChananOnOtherIssurimRule] (sc : ChananDropScenario) : ChananOutcome :=
  match Seif02.seif_92_2_restOfPotPreChanan sc with
  | some out => out
  | none     => Seif04.seif_92_4_restOfPotStirredLater sc

end HalachaLib.YorehDeah.Siman92
