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

/-- Pure halachic outcome for eating non-blood animal flesh/parts (Devarim 14:21 / SA YD 79:1). -/
inductive FleshEatingOutcome where
  | nonKosherFlesh (tier : NormTier) -- SA YD 79:1: non-kosher animal flesh/parts (*Lav*)
  | neveilahFlesh (tier : NormTier)  -- Devarim 14:21: non-kosher-slaughtered kosher livestock (*Lav*; mutar b'hana'ah alone)
  | humanFlesh (tier : NormTier)     -- SA YD 79:1 / Rambam MA 2:3: human flesh (*Issur Aseh*)
  | kosherSpeciesExcluded            -- SA YD 79: kosher-slaughtered kosher species
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Module (Devarim 14:21 / SA YD 79:1) -/

/-! ### Se'if 79:1 — Non-Kosher Animal, *Neveilah*, & Human Flesh (*Ma'achalos Asuros*)
> **שולחן ערוך יורה דעה עט:א:** סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות... (בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג'...)
> **דברים יד:כא:** לֹ֣א תֹאכְל֣וּ כׇל־נְ֠בֵלָ֠ה לַגֵּ֨ר אֲשֶׁר־בִּשְׁעָרֶ֜יךָ תִּתְּנֶ֣נָּה וַאֲכָלָ֗הּ א֤וֹ מָכֹר֙ לְנׇכְרִ֔י -/
namespace Seif01

/-- Pure eating evaluation for non-blood meat/egg portions across all `AnimalKind`s (Rule A exhaustive). -/
def evalFleshEating : AnimalKind → FleshEatingOutcome
  | .behemahTemeah            => .nonKosherFlesh .doraisa
  | .behemahTehorahNeveilah _ => .neveilahFlesh .doraisa
  | .human                    => .humanFlesh .doraisa
  | .behemahTehorah _ | .chayahTehorah | .ofTahor | .dagTahor | .chagavTahor => .kosherSpeciesExcluded

end Seif01

/-! ## Compose Layer — Pure Siman 79 Evaluator -/

export Seif01 (evalFleshEating)

end HalachaLib.YorehDeah.Siman79
