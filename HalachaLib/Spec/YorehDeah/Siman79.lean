import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman79` — Shulchan Aruch Yoreh De'ah Siman 79 (*Ma'achalos Asuros*, Se'if 1)

Pure, human-auditable halachic specification for non-kosher animal flesh and human flesh prohibitions
(SA YD 79:1 / Rambam *Ma'achalos Asuros* 2:3). Pure types and Rule A exhaustive rules ONLY—zero string
literals, zero citation prose (`Text/YorehDeah/Siman79.lean`), and zero proofs (`Proofs/YorehDeah/Siman79.lean`).
-/

namespace HalachaLib.YorehDeah.Siman79

open HalachaLib

/-- Pure halachic outcome for eating non-blood animal flesh/parts (SA YD 79:1). -/
inductive FleshEatingOutcome where
  | nonKosherFlesh (tier : NormTier) -- SA YD 79:1: non-kosher animal flesh/parts (*Lav*)
  | humanFlesh (tier : NormTier)     -- SA YD 79:1 / Rambam MA 2:3: human flesh (*Issur Aseh*)
  | kosherSpeciesExcluded            -- SA YD 79: kosher species
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Module (SA YD 79:1) -/

/-! ### Se'if 79:1 — Non-Kosher Animal & Human Flesh (*Ma'achalos Asuros*)
> **שולחן ערוך יורה דעה עט:א:** סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות... (בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג'...) -/
namespace Seif01

/-- Pure eating evaluation for non-blood meat/egg portions across all `AnimalKind`s (Rule A exhaustive). -/
def evalFleshEating : AnimalKind → FleshEatingOutcome
  | .behemahTemeah => .nonKosherFlesh .doraisa
  | .human => .humanFlesh .doraisa
  | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor => .kosherSpeciesExcluded

end Seif01

/-! ## Compose Layer — Pure Siman 79 Evaluator -/

export Seif01 (evalFleshEating)

end HalachaLib.YorehDeah.Siman79
