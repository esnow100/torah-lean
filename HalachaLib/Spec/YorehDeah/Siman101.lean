import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman101` — Shulchan Aruch Yoreh De'ah Siman 101 (Se'if 1)

Pure, human-auditable halachic specification for *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv*
(SA & Rema YD 101:1 — a dignified forbidden piece is not nullified, even if only *D'Rabbanan* per
Rema). Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman101.lean`), and zero proofs (`Proofs/YorehDeah/Siman101.lean`).
-/

namespace HalachaLib.YorehDeah.Siman101

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA & Rema YD 101:1) -/

/-! ### Se'if 101:1 — *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (`חתיכה הראויה להתכבד`)
> **שולחן ערוך יורה דעה קא:א:** חתיכה הראויה להתכבד דינה כבריה דאפילו באלף לא בטלה ואפילו אם היא אסורה בהנאה כיון שאם תתבטל היתה מותרת וראויה להתכבד:
> **הגה (רמ"א):** ואפילו אינה אסורה רק מדרבנן אינה בטילה (ב"י בשם הרמב"ם)... -/
namespace Seif01

/-- Pure halachic outcome for *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (SA & Rema YD 101:1). -/
inductive DavarChashuvOutcome where
  | locked (iss : Option IssurId) (tier : NormTier)
  | noDavarChashuv
  deriving DecidableEq, Repr

/-- Whether any positive-volume forbidden item is a dignified piece (*Davar Chashuv*, SA YD 101:1). -/
def hasDavarChashuvLock (forbItems : List PotIngredient) : Bool :=
  forbItems.any (fun x => x.isDavarChashuv)

/-- Filter positive-volume forbidden items strictly to those carrying the *Davar Chashuv* lock. -/
def davarChashuvLockedItems (forbItems : List PotIngredient) : List PotIngredient :=
  forbItems.filter (fun x => x.isDavarChashuv)

/-- Pure evaluation of the *Davar Chashuv* lock on a list of positive-volume forbidden items,
attributing primary *issur* and strictest tier strictly to `davarChashuvLockedItems`. -/
def evalDavarChashuvOutcome (forbItems : List PotIngredient) : DavarChashuvOutcome :=
  if hasDavarChashuvLock forbItems then
    let locked := davarChashuvLockedItems forbItems
    .locked (primaryForbiddenIssur? locked) (strictestForbiddenTier locked)
  else
    .noDavarChashuv

end Seif01

/-! ## Compose Layer — Pure Siman 101 Exports -/

export Seif01 (DavarChashuvOutcome hasDavarChashuvLock davarChashuvLockedItems evalDavarChashuvOutcome)

end HalachaLib.YorehDeah.Siman101
