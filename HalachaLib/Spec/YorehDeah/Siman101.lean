import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman101` — Shulchan Aruch Yoreh De'ah Siman 101 (Se'if 1)

Pure, human-auditable halachic specification for *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv*
(SA & Rema YD 101:1 — a dignified forbidden piece is never nullified, even if only *D'Rabbanan* per
Rema). Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman101.lean`), and zero proofs (`Proofs/YorehDeah/Siman101.lean`).
-/

namespace HalachaLib.YorehDeah.Siman101

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA & Rema YD 101:1) -/

namespace Seif01

/-- Pure halachic outcome for *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (SA & Rema YD 101:1). -/
inductive DavarChashuvOutcome where
  | locked (iss : Option IssurId) (tier : NormTier)
  | noDavarChashuv
  deriving DecidableEq, Repr

/-- Filter pot ingredients strictly to forbidden items carrying the *Davar Chashuv* lock
(`x.isForbidden && x.isDavarChashuv`). -/
def davarChashuvLockedItems (xs : List PotIngredient) : List PotIngredient :=
  xs.filter (fun x => x.isForbidden && x.isDavarChashuv)

/-- Whether any forbidden item in `xs` is a dignified piece (*Davar Chashuv*, SA & Rema YD 101:1). -/
def hasDavarChashuvLock (xs : List PotIngredient) : Bool :=
  xs.any (fun x => x.isForbidden && x.isDavarChashuv)

/-- **SA & Rema YD 101:1 — *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (`חתיכה הראויה להתכבד`):**
> **שולחן ערוך יורה דעה קא:א:**
> "חתיכה הראויה להתכבד דינה כבריה דאפילו באלף לא בטלה ואפילו אם היא אסורה בהנאה כיון שאם תתבטל היתה מותרת וראויה להתכבד:"
> **הגה (רמ"א):**
> "ואפילו אינה אסורה רק מדרבנן אינה בטילה (ב"י בשם הרמב"ם):"

Attributes primary *issur* (preserving *Kares* > *Lav* > *D'Rabbanan*) and strictest tier strictly
to `davarChashuvLockedItems xs`. -/
def seif_101_1_davarChashuv (xs : List PotIngredient) : DavarChashuvOutcome :=
  let locked := davarChashuvLockedItems xs
  if locked.isEmpty then
    .noDavarChashuv
  else
    .locked (primaryForbiddenIssur? locked) (strictestForbiddenTier locked)

/-- Alias for `seif_101_1_davarChashuv`. -/
abbrev evalDavarChashuvOutcome := seif_101_1_davarChashuv

end Seif01

/-! ## Compose Layer — Pure Siman 101 Exports -/

export Seif01
  (DavarChashuvOutcome hasDavarChashuvLock davarChashuvLockedItems
   seif_101_1_davarChashuv evalDavarChashuvOutcome)

end HalachaLib.YorehDeah.Siman101
