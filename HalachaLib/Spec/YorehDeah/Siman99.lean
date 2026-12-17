import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman99` — Shulchan Aruch Yoreh De'ah Siman 99 (Se'if 5 & *Ma'amid*)

Pure, human-auditable halachic specification for:
- **Se'if 99:5** (`Seif05.seif_99_5_einMevatlin`): *Ein Mevatlin Issur L'Chatchila* and *k'nas*
  scope across `PotQueryKind` (including *ולשאר כל אדם מותר* for third parties)
- **SA & Rema YD 87:11 / 99** (`Seif05.seif_87_11_soleMaamidInPot`): *Davar HaMa'amid Lo Batel*
  non-nullifiable lock predicate on multi-ingredient pots.

Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman99.lean`), and zero proofs (`Proofs/YorehDeah/Siman99.lean`).
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## Isolated Se'if Micro-Module (SA YD 99:5 & *Ma'amid*) -/

namespace Seif05

/-- Pure halachic outcome for *Ein Mevatlin Issur L'Chatchila* & *k'nas* scope (SA YD 99:5). -/
inductive EinMevatlinOutcome where
  | permittedAccidental           -- Accidental / b'shogeg mixture permitted
  | forbiddenDeliberateLchatchila -- Deliberate mixing/adding heter l'chatchila forbidden (D'Rabbanan)
  | forbiddenKnasNullifier        -- Deliberate nullification forbidden (k'nas) to nullifier/beneficiary (D'Rabbanan)
  | permittedThirdParty           -- After deliberate nullification in 60x, permitted to all others (ולשאר כל אדם מותר)
  deriving DecidableEq, Repr

/-- Pure halachic outcome for the *Sole Ma'amid* non-nullifiable lock (SA & Rema YD 87:11 / 99). -/
inductive SoleMaamidOutcome where
  | locked (iss : Option IssurId) (tier : NormTier)
  | noSoleMaamid
  deriving DecidableEq, Repr

/-- **SA YD 99:5 — *Ein Mevatlin Issur L'Chatchila* & *K'nas* Scope:**
> **שולחן ערוך יורה דעה צט:ה:**
> "אין מבטלין איסור לכתחילה ואפילו נפל לתוך היתר שאין בו שיעור לבטלו אין מוסיפין עליו היתר כדי לבטלו. עבר וביטלו או שריבה עליו אם בשוגג מותר ואם במזיד אסור למבטל עצמו אם הוא שלו וכן למי שנתבטל בשבילו... ולשאר כל אדם מותר:"

Rule A exhaustive across all `PotQueryKind` constructors. -/
def seif_99_5_einMevatlin : PotQueryKind → EinMevatlinOutcome
  | .eatAccidentalMixture          => .permittedAccidental
  | .deliberateMixLchatchila       => .forbiddenDeliberateLchatchila
  | .eatAfterDeliberateBitul true  => .forbiddenKnasNullifier
  | .eatAfterDeliberateBitul false => .permittedThirdParty

/-- Whether `seif_99_5_einMevatlin` prohibits the given `PotQueryKind` (Rule A exhaustive). -/
def isEinMevatlinForbidden : PotQueryKind → Bool
  | .eatAccidentalMixture          => false
  | .deliberateMixLchatchila       => true
  | .eatAfterDeliberateBitul true  => true
  | .eatAfterDeliberateBitul false => false

/-- Filter pot ingredients strictly to positive-volume forbidden items carrying the
*Sole Ma'amid* lock (`x.isForbidden && x.isSoleMaamid && x.volume > 0`). -/
def soleMaamidLockedItems (xs : List PotIngredient) : List PotIngredient :=
  xs.filter (fun x => x.isForbidden && x.isSoleMaamid && x.volume > 0)

/-- Whether any positive-volume forbidden item is an intrinsically forbidden sole coagulant
(*Davar HaMa'amid*, SA & Rema YD 87:11 / 99). -/
def hasSoleMaamidLock (xs : List PotIngredient) : Bool :=
  xs.any (fun x => x.isForbidden && x.isSoleMaamid && x.volume > 0)

/-- **SA & Rema YD 87:11 — *Davar HaMa'amid Lo Batel* (Sole Active Coagulant in Pot):**
> **שולחן ערוך יורה דעה פז:יא:**
> "אבל המעמיד בעור קיבת נבילה וטריפה ובהמה טמאה אוסר בכל שהוא:"
> **הגה (רמ"א):**
> "משום דדבר האסור בעצמו ומעמיד אפילו באלף לא בטיל (כ"כ ב"י לדעת הרשב"א ור"ן):"
-/
def seif_87_11_soleMaamidInPot (xs : List PotIngredient) : SoleMaamidOutcome :=
  let locked := soleMaamidLockedItems xs
  if locked.isEmpty then
    .noSoleMaamid
  else
    .locked (primaryForbiddenIssur? locked) (strictestForbiddenTier locked)

end Seif05

/-! ## Compose Layer — Pure Siman 99 Exports -/

export Seif05
  (EinMevatlinOutcome SoleMaamidOutcome
   seif_99_5_einMevatlin isEinMevatlinForbidden
   hasSoleMaamidLock soleMaamidLockedItems seif_87_11_soleMaamidInPot)

end HalachaLib.YorehDeah.Siman99
