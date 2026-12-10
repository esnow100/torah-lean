import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman99` — Shulchan Aruch Yoreh De'ah Siman 99 (Se'if 5 & *Ma'amid*)

Pure, human-auditable halachic specification for *Ein Mevatlin Issur L'Chatchila* (SA YD 99:5)
and the *Sole Ma'amid* (*Davar HaMa'amid Lo Batel*, SA YD 87:11 / 99) non-nullifiable lock
predicate. Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman99.lean`), and zero proofs (`Proofs/YorehDeah/Siman99.lean`).
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA YD 99:5 & *Ma'amid*) -/

/-! ### Se'if 99:5 — *Ein Mevatlin Issur L'Chatchila* & *Sole Ma'amid* (`דבר המעמיד`)
> **שולחן ערוך יורה דעה צט:ה:** אין מבטלין איסור לכתחילה ואפילו נפל לתוך היתר שאין בו שיעור לבטלו אין מוסיפין עליו היתר כדי לבטלו. עבר וביטלו או שריבה עליו אם בשוגג מותר ואם במזיד אסור למבטל עצמו אם הוא שלו וכן למי שנתבטל בשבילו... -/
namespace Seif05

/-- Pure halachic outcome for *Ein Mevatlin Issur L'Chatchila* (SA YD 99:5). -/
inductive EinMevatlinOutcome where
  | forbiddenEinMevatlin
  | permittedBdieved
  deriving DecidableEq, Repr

/-- Whether *Ein Mevatlin Issur L'Chatchila* forbids relying on *bitul* (Rule A exhaustive). -/
def isEinMevatlinTriggered (intentional : Bool) (ctx : RulingContext) : Bool :=
  match ctx with
  | .lchatchila => true
  | .bdieved    => intentional

/-- Pure evaluation of *Ein Mevatlin Issur L'Chatchila* (SA YD 99:5). -/
def evalEinMevatlinOutcome (intentional : Bool) (ctx : RulingContext) : EinMevatlinOutcome :=
  if isEinMevatlinTriggered intentional ctx then
    .forbiddenEinMevatlin
  else
    .permittedBdieved

/-- Whether any positive-volume forbidden item is an intrinsically forbidden sole coagulant
(*Davar HaMa'amid*, SA YD 87:11 / 99). -/
def hasSoleMaamidLock (forbItems : List PotIngredient) : Bool :=
  forbItems.any (fun x => x.isSoleMaamid)

/-- Filter forbidden items strictly to those carrying the *Sole Ma'amid* lock. -/
def soleMaamidLockedItems (forbItems : List PotIngredient) : List PotIngredient :=
  forbItems.filter (fun x => x.isSoleMaamid)

end Seif05

/-! ## Compose Layer — Pure Siman 99 Exports -/

export Seif05
  (EinMevatlinOutcome isEinMevatlinTriggered evalEinMevatlinOutcome
   hasSoleMaamidLock soleMaamidLockedItems)

end HalachaLib.YorehDeah.Siman99
