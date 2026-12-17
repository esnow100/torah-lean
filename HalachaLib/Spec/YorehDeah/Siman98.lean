import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman98` — Shulchan Aruch Yoreh De'ah Siman 98 (Se'ifim 1 & 9)

Pure, human-auditable halachic specification for:
- **Se'if 98:1** (`Seif01`): 60× *Bitul b'Shishim* (`seif_98_1_bitulBShishim`)
- **Se'if 98:9** (`Seif09`): Per-*issur* 60× *bitul* where distinct *issurim* join *heter*
  (`seif_98_9_distinctIssurim`), with exact *D'Oraisa* vs. *D'Rabbanan* tier separation and
  order-invariant *Kares > Lav > D'Rabbanan* priority.

Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman98.lean`), and zero proofs (`Proofs/YorehDeah/Siman98.lean`).
-/

namespace HalachaLib.YorehDeah.Siman98

open HalachaLib

/-! ## Isolated Se'if Micro-Modules (SA YD 98:1 & 98:9) -/

namespace Seif01

/-- Positive-volume forbidden ingredients inside a multi-ingredient mixture. -/
def positiveForbiddenItems (ingredients : List PotIngredient) : List PotIngredient :=
  ingredients.filter (fun x => x.isForbidden && x.volume > 0)

/-- **SA YD 98:1 — 60× *Bitul b'Shishim* (`ביטול בשישים`):**
> **שולחן ערוך יורה דעה צח:א:**
> "...משערינן בס' ... (ואין נוהגים עכשיו לסמוך אגוי ומשערינן הכל בס'):"

Returns `true` iff `otherVol ≥ 60 * issurVol` (or `issurVol = 0`). -/
def seif_98_1_bitulBShishim (otherVol issurVol : Nat) : Bool :=
  hasSixtyFold otherVol issurVol

/-- Alias for `seif_98_1_bitulBShishim`. -/
abbrev meetsSixtyFold := seif_98_1_bitulBShishim

end Seif01

namespace Seif09

/-- Pure per-*issur* evaluation outcome under SA YD 98:1 & 98:9. -/
inductive SingleIssurBitulOutcome where
  | belowSixtyDoraisa (iss : IssurId) (dorVol otherVol : Nat)
  | belowSixtyDerabanan (iss : IssurId) (issVol otherVol : Nat)
  | nullified (iss : IssurId) (issVol otherVol : Nat)
  deriving DecidableEq, Repr

/-- A single distinct `IssurId` that failed 60× *bitul*, recording its exact failing `NormTier`,
forbidden volume tested, and non-same-issur volume (`otherVol = totalPotVol - totalVolForIssur`). -/
structure FailingIssur where
  issur    : IssurId
  tier     : NormTier
  forbVol  : Nat
  otherVol : Nat
  deriving DecidableEq, Repr

/-- Fine-grained severity of a `FailingIssur` (preserving *Kares* > *Lav* > *D'Rabbanan*). -/
def FailingIssur.severity (f : FailingIssur) : ProhibitionSeverity :=
  issurSeverityForPot f.issur f.tier

/-- Pure multi-*issur* pot ratio outcome under SA YD 98:1 & 98:9. -/
inductive BitulRatioOutcome where
  | noForbidden
  | belowSixtyFold (failing : List FailingIssur) (strictest : FailingIssur)
  | sixtyFoldMet (primaryIss : Option IssurId)
  deriving DecidableEq, Repr

/-- **SA YD 98:9 — Per-*Issur* 60× Evaluation (Distinct *Issurim* Join *Heter* & Tier Separation):**
> **שולחן ערוך יורה דעה צח:ט:**
> "קדירה שיש בה נ"ט זיתים היתר ונפלו בה שני זיתים אחד של דם ואחד של חלב כל אחד מצטרף עם הנ"ט של היתר לבטל חבירו:"
> **ש"ך ס"ק לג:** "דסברא הוא דכל איסור בטל כשאינו יכול ליתן טעם בהיתר וטעם דם וחלב אינו שוה הרי נתבטל טעם החלב בס' וטעם הדם בס' דמה לי איסור המבטל איסור ומה לי היתר המבטל איסור..."

For a single active `IssurId`:
1. `otherV := totalPotVol xs - totalVolForIssur xs iss` (all *heter* PLUS all other distinct *issurim*).
2. Checks *D'Oraisa* volume first: if `dorV > 0` and `otherV < 60 * dorV`, fails at `.doraisa`.
3. Otherwise checks total volume of `iss`: if `otherV < 60 * issV`, fails at `.derabanan`
   (a nullified *D'Oraisa* item NEVER upgrades a failing *D'Rabbanan* item to *D'Oraisa*!).
4. Otherwise `iss` is nullified in 60×. -/
def seif_98_9_evalSingleIssur (xs : List PotIngredient) (iss : IssurId) : SingleIssurBitulOutcome :=
  let totalV := totalPotVol xs
  let issV := totalVolForIssur xs iss
  let dorV := doraisaVolForIssur xs iss
  let otherV := totalV - issV
  if dorV > 0 && !Seif01.seif_98_1_bitulBShishim otherV dorV then
    .belowSixtyDoraisa iss dorV otherV
  else if !Seif01.seif_98_1_bitulBShishim otherV issV then
    .belowSixtyDerabanan iss issV otherV
  else
    .nullified iss issV otherV

/-- Extract a `FailingIssur` from a `SingleIssurBitulOutcome`, if it failed 60×. -/
def SingleIssurBitulOutcome.toFailing? : SingleIssurBitulOutcome → Option FailingIssur
  | .belowSixtyDoraisa iss dorV otherV   => some ⟨iss, .doraisa, dorV, otherV⟩
  | .belowSixtyDerabanan iss issV otherV => some ⟨iss, .derabanan, issV, otherV⟩
  | .nullified _ _ _                     => none

/-- All distinct active `IssurId`s in `xs` that fail 60× *bitul* under SA YD 98:1 & 98:9. -/
def failingIssurim (xs : List PotIngredient) : List FailingIssur :=
  (distinctActiveIssurIds xs).filterMap (fun iss => (seif_98_9_evalSingleIssur xs iss).toFailing?)

/-- Pick the strictly highest-severity `FailingIssur` regardless of list order
(*Kares* > *Lav* > *Unspecified D'Oraisa* > *D'Rabbanan*). -/
def strictestFailingIssur? (fs : List FailingIssur) : Option FailingIssur :=
  fs.foldl (fun acc f =>
    match acc with
    | none      => some f
    | some best => if f.severity.rank > best.severity.rank then some f else some best) none

/-- **SA YD 98:9 — Multi-*Issur* Pot 60× Evaluation (Distinct *Issurim* & Strictest-Tier Selection):**
> **שולחן ערוך יורה דעה צח:ט:**
> "קדירה שיש בה נ"ט זיתים היתר ונפלו בה שני זיתים אחד של דם ואחד של חלב כל אחד מצטרף עם הנ"ט של היתר לבטל חבירו:"
> **ש"ך ס"ק לג:** "דסברא הוא דכל איסור בטל כשאינו יכול ליתן טעם בהיתר וטעם דם וחלב אינו שוה הרי נתבטל טעם החלב בס' וטעם הדם בס' דמה לי איסור המבטל איסור ומה לי היתר המבטל איסור..."

Evaluates every distinct positive-volume `IssurId` against `totalPotVol - totalVolForIssur`
and returns `.belowSixtyFold` with ALL failing *issurim* plus the strictest failing *issur*
(preserving *Kares* > *Lav* > *D'Rabbanan* regardless of list order), or `.sixtyFoldMet` if all
distinct *issurim* are nullified in 60×. -/
def seif_98_9_distinctIssurim (ingredients : List PotIngredient) : BitulRatioOutcome :=
  let forbItems := Seif01.positiveForbiddenItems ingredients
  if forbItems.isEmpty then
    .noForbidden
  else
    let failing := failingIssurim ingredients
    match strictestFailingIssur? failing with
    | some strictest => .belowSixtyFold failing strictest
    | none           => .sixtyFoldMet (primaryForbiddenIssur? forbItems)

end Seif09

/-! ## Compose Layer — Pure Siman 98 Exports -/

export Seif01 (positiveForbiddenItems seif_98_1_bitulBShishim meetsSixtyFold)
export Seif09
  (SingleIssurBitulOutcome FailingIssur BitulRatioOutcome
   seif_98_9_evalSingleIssur failingIssurim strictestFailingIssur? seif_98_9_distinctIssurim)

/-- Alias for `seif_98_9_distinctIssurim`. -/
abbrev evalBitulRatioOutcome := Seif09.seif_98_9_distinctIssurim

end HalachaLib.YorehDeah.Siman98
