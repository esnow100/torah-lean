import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman98` — Shulchan Aruch Yoreh De'ah Siman 98 (Se'if 1)

Pure, human-auditable halachic specification for *Bitul b'Shishim* (60× volume nullification,
SA YD 98:1). Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation
prose (`Text/YorehDeah/Siman98.lean`), and zero proofs (`Proofs/YorehDeah/Siman98.lean`).
-/

namespace HalachaLib.YorehDeah.Siman98

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA YD 98:1) -/

/-! ### Se'if 98:1 — 60× *Bitul b'Shishim* (`ביטול בשישים`)
> **שולחן ערוך יורה דעה צח:א:** ...משערינן בס'... (ואין נוהגים עכשיו לסמוך אגוי ומשערינן הכל בס'): -/
namespace Seif01

/-- Pure halachic outcome for 60× *Bitul b'Shishim* volume evaluation (SA YD 98:1). -/
inductive BitulRatioOutcome where
  | noForbidden
  | belowSixtyFold (iss : Option IssurId) (tier : NormTier)
  | sixtyFoldMet (iss : Option IssurId)
  deriving DecidableEq, Repr

/-- Positive-volume forbidden ingredients inside a multi-ingredient mixture. -/
def positiveForbiddenItems (ingredients : List PotIngredient) : List PotIngredient :=
  ingredients.filter (fun x => x.isForbidden && x.volume > 0)

/-- Whether permitted volume satisfies the 60× nullification threshold against forbidden volume. -/
def meetsSixtyFold (permV forbV : Nat) : Bool :=
  hasSixtyFold permV forbV

/-- Pure evaluation of the 60× *Bitul b'Shishim* volume ratio across a pot's ingredients (SA YD 98:1). -/
def evalBitulRatioOutcome (ingredients : List PotIngredient) : BitulRatioOutcome :=
  let forbItems := positiveForbiddenItems ingredients
  if forbItems.isEmpty then
    .noForbidden
  else
    let permV := totalPermittedVol ingredients
    let forbV := totalForbiddenVol ingredients
    let iss := primaryForbiddenIssur? forbItems
    let tier := strictestForbiddenTier forbItems
    if meetsSixtyFold permV forbV then
      .sixtyFoldMet iss
    else
      .belowSixtyFold iss tier

end Seif01

/-! ## Compose Layer — Pure Siman 98 Exports -/

export Seif01 (BitulRatioOutcome positiveForbiddenItems meetsSixtyFold evalBitulRatioOutcome)

end HalachaLib.YorehDeah.Siman98
