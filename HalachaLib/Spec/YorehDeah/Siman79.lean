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

/-- Pure halachic outcome for eating non-blood animal flesh/parts (Devarim 14:21 / Shemos 22:30 / SA YD 79:1). -/
inductive FleshEatingOutcome where
  | nonKosherFlesh (tier : NormTier) -- SA YD 79:1: non-kosher animal flesh/parts (*Lav*)
  | neveilahFlesh (tier : NormTier)  -- Devarim 14:21: non-kosher-slaughtered kosher behemah/chayah/of (*Lav*)
  | treifahFlesh (tier : NormTier)   -- Shemos 22:30: treifah kosher behemah/chayah/of (*Lav*)
  | humanFlesh (tier : NormTier)     -- SA YD 79:1 / Rambam MA 2:3: human flesh (*Issur Aseh*)
  | kosherSpeciesExcluded            -- SA YD 79: kosher-slaughtered species (or fish/locusts needing no shechitah)
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Module (Devarim 14:21 / Shemos 22:30 / SA YD 79:1) -/

/-! ### Se'if 79:1 — Non-Kosher Animal, *Neveilah*, *Treifah*, & Human Flesh (*Ma'achalos Asuros*)
> **שולחן ערוך יורה דעה עט:א:** סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות... (בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג'...)
> **דברים יד:כא:** לֹ֣א תֹאכְל֣וּ כׇל־נְ֠בֵלָ֠ה לַגֵּ֨ר אֲשֶׁר־בִּשְׁעָרֶ֜יךָ תִּתְּנֶ֣נָּה וַאֲכָלָ֗הּ א֤וֹ מָכֹר֙ לְנׇכְרִ֔י
> **שמות כב:ל:** וּבָשָׂר בַּשָּׂדֶה טְרֵפָה לֹא תֹאכֵלוּ לַכֶּלֶב תַּשְׁלִכוּן אֹתוֹ -/
namespace Seif01

/-- Pure eating evaluation for non-blood meat/egg portions across `AnimalKind × ShechitaStatus`
(Rule A exhaustive). Fish (`dagTahor`) and locusts (`chagavTahor`) require no *shechitah* (YD 13:1). -/
def evalFleshEating (k : AnimalKind) (st : ShechitaStatus := .kosher) : FleshEatingOutcome :=
  match k with
  | .behemahTemeah => .nonKosherFlesh .doraisa
  | .human         => .humanFlesh .doraisa
  | .dagTahor | .chagavTahor => .kosherSpeciesExcluded
  | .behemahTehorah _ | .chayahTehorah | .ofTahor =>
    match st with
    | .kosher   => .kosherSpeciesExcluded
    | .neveilah => .neveilahFlesh .doraisa
    | .treifah  => .treifahFlesh .doraisa

end Seif01

/-! ## Compose Layer — Pure Siman 79 Evaluator -/

export Seif01 (evalFleshEating)

end HalachaLib.YorehDeah.Siman79
