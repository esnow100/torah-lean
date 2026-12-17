import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman100` — Shulchan Aruch Yoreh De'ah Siman 100 (Se'if 1)

Pure, human-auditable halachic specification for *Beryah Lo Batlah* (SA YD 100:1 & 100:3 — a
whole, intact forbidden creature is never nullified even in 1000×, at **ANY volume including `0`**).
Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman100.lean`), and zero proofs (`Proofs/YorehDeah/Siman100.lean`).
-/

namespace HalachaLib.YorehDeah.Siman100

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA YD 100:1 & 100:3) -/

namespace Seif01

/-- Pure halachic outcome for *Beryah Lo Batlah* lock evaluation (SA YD 100:1). -/
inductive BeryahOutcome where
  | locked (iss : Option IssurId) (tier : NormTier)
  | noBeryah
  deriving DecidableEq, Repr

/-- Filter pot ingredients strictly to forbidden *Beryah* items (`x.isForbidden && x.isBeryah`),
explicitly WITHOUT requiring `x.volume > 0` (Audit #5: even a tiny whole creature rounded to
`0` mL is STILL a *Beryah*!). -/
def beryahLockedItems (xs : List PotIngredient) : List PotIngredient :=
  xs.filter (fun x => x.isForbidden && x.isBeryah)

/-- Whether any forbidden item in `xs` is a whole intact creature (*Beryah*, SA YD 100:1),
at ANY volume including `0`. -/
def hasBeryahLock (xs : List PotIngredient) : Bool :=
  xs.any (fun x => x.isForbidden && x.isBeryah)

/-- **SA YD 100:1 & 100:3 — *Beryah Lo Batlah* (`בריה אינה בטלה אפילו באלף`):**
> **שולחן ערוך יורה דעה ק:א:**
> "בריה דהיינו כגון נמלה או עוף טמא וגיד הנשה ואבר מן החי וביצה שיש בה אפרוח וכיוצא בהם אפילו באלף לא בטלה ואין לו דין בריה אלא אם כן הוא דבר שהיה בו חיות... וכן צריך שיהיה שלם:"
> **שולחן ערוך יורה דעה ק:ג:**
> "קדרה של מרק שנפל שם בריה ונאבדה אסור הכל:"

Crucially does **NOT** filter out `volume = 0`: attributes primary *issur* (preserving *Kares* >
*Lav* > *D'Rabbanan*) and strictest tier strictly to `beryahLockedItems xs`. -/
def seif_100_1_beryah (xs : List PotIngredient) : BeryahOutcome :=
  let locked := beryahLockedItems xs
  if locked.isEmpty then
    .noBeryah
  else
    .locked (primaryForbiddenIssur? locked) (strictestForbiddenTier locked)

/-- Alias for `seif_100_1_beryah`. -/
abbrev evalBeryahOutcome := seif_100_1_beryah

end Seif01

/-! ## Compose Layer — Pure Siman 100 Exports -/

export Seif01 (BeryahOutcome hasBeryahLock beryahLockedItems seif_100_1_beryah evalBeryahOutcome)

end HalachaLib.YorehDeah.Siman100
