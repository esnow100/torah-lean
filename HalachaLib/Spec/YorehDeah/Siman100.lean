import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman100` — Shulchan Aruch Yoreh De'ah Siman 100 (Se'if 1)

Pure, human-auditable halachic specification for *Beryah Lo Batlah* (SA YD 100:1 — a whole,
intact forbidden creature is never nullified even in 1000×). Pure types and Rule A exhaustive
rules ONLY—zero string literals, zero citation prose (`Text/YorehDeah/Siman100.lean`), and
zero proofs (`Proofs/YorehDeah/Siman100.lean`).
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA YD 100:1) -/

/-! ### Se'if 100:1 — *Beryah Lo Batlah* (`בריה אינה בטלה אפילו באלף`)
> **שולחן ערוך יורה דעה ק:א:** בריה דהיינו כגון נמלה או עוף טמא וגיד הנשה ואבר מן החי וביצה שיש בה אפרוח וכיוצא בהם אפילו באלף לא בטלה... -/
namespace Seif01

/-- Pure halachic outcome for *Beryah Lo Batlah* lock evaluation (SA YD 100:1). -/
inductive BeryahOutcome where
  | locked (iss : Option IssurId) (tier : NormTier)
  | noBeryah
  deriving DecidableEq, Repr

/-- Whether any positive-volume forbidden item is a whole intact creature (*Beryah*, SA YD 100:1). -/
def hasBeryahLock (forbItems : List PotIngredient) : Bool :=
  forbItems.any (fun x => x.isBeryah)

/-- Filter positive-volume forbidden items strictly to those carrying the *Beryah* lock. -/
def beryahLockedItems (forbItems : List PotIngredient) : List PotIngredient :=
  forbItems.filter (fun x => x.isBeryah)

/-- Pure evaluation of the *Beryah Lo Batlah* lock on a list of positive-volume forbidden items,
attributing primary *issur* and strictest tier strictly to `beryahLockedItems`. -/
def evalBeryahOutcome (forbItems : List PotIngredient) : BeryahOutcome :=
  if hasBeryahLock forbItems then
    let locked := beryahLockedItems forbItems
    .locked (primaryForbiddenIssur? locked) (strictestForbiddenTier locked)
  else
    .noBeryah

end Seif01

/-! ## Compose Layer — Pure Siman 100 Exports -/

export Seif01 (BeryahOutcome hasBeryahLock beryahLockedItems evalBeryahOutcome)

end HalachaLib.YorehDeah.Siman100
