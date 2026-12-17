import HalachaLib.Core
import HalachaLib.Ontology

/-!
# `HalachaLib.Spec.YorehDeah.Siman79` — Shulchan Aruch Yoreh De'ah Siman 79 (*Ma'achalos Asuros*, Se'if 1)

Pure, human-auditable halachic specification for non-kosher animal flesh, *neveilah*, *treifah*,
and human flesh prohibitions (SA & Rema YD 79:1 / Rambam *Ma'achalos Asuros* 2:3 / Devarim 14:21 / Shemos 22:30).
Pure types and Rule A exhaustive rules ONLY—zero string literals, zero citation prose
(`Text/YorehDeah/Siman79.lean`), and zero proofs (`Proofs/YorehDeah/Siman79.lean`).
-/

namespace HalachaLib.YorehDeah.Siman79

open HalachaLib

/-- Pure halachic outcome for eating animal flesh/parts (Devarim 14:21 / Shemos 22:30 / SA & Rema YD 79:1). -/
inductive FleshEatingOutcome where
  | nonKosherFlesh (tier : NormTier) -- SA YD 79:1: non-kosher mammal flesh/parts (*Lav*)
  | neveilahFlesh (tier : NormTier)  -- Devarim 14:21: non-kosher-slaughtered kosher behemah/chayah/of (*Lav*)
  | treifahFlesh (tier : NormTier)   -- Shemos 22:30: treifah kosher behemah/chayah/of (*Lav*)
  | humanFlesh (tier : NormTier)     -- Rema YD 79:1 / Rambam MA 2:3: human flesh (*Issur Aseh*)
  | humanBloodDelegatedToSiman66     -- SA YD 79:1 / 66:10: human blood governed by YD 66:10, not YD 79:1 flesh
  | kosherSpeciesExcluded            -- SA YD 79:1: kosher-slaughtered species (incl. *ben pekua* shalil, fish, locusts)
  deriving DecidableEq, Repr

/-! ## Isolated Se'if Micro-Module (Devarim 14:21 / Shemos 22:30 / SA & Rema YD 79:1) -/

namespace Seif01

/-- Helper mapping `ShechitaStatus` for kosher *behemah*, *chayah*, and *of*
(Rule A exhaustive over `ShechitaStatus`). -/
def evalKosherSpeciesShechitaStatus : ShechitaStatus → FleshEatingOutcome
  | .kosher   => .kosherSpeciesExcluded
  | .neveilah => .neveilahFlesh .doraisa
  | .treifah  => .treifahFlesh .doraisa

/-- **SA & Rema YD 79:1 — Non-Kosher Mammal, *Neveilah*, *Treifah*, & Human Flesh (*Ma'achalos Asuros*):**
> **שולחן ערוך יורה דעה עט:א:**
> "סימני בהמה וחיה נתפרשו בתורה והם שני סימנים: מעלת גרה ופרסותיה סדוקות..."
> **הגה (רמ"א):**
> "(בשר אדם אסור לאכלו מן התורה) (ר״ן פרק אף על פי ורמב״ם פ״ב דמאכלות אסורות דין ג' והרב המגיד וקרבן אהרן ... דלא כמשמע בתוספות פרק אף על פי ורא״ש דבשר אדם אינו אסור מן התורה):"
> **דברים יד:כא:** לֹ֣א תֹאכְל֣וּ כׇל־נְ֠בֵלָ֠ה לַגֵּ֨ר אֲשֶׁר־בִּשְׁעָרֶ֜יךָ תִּתְּנֶ֣נָּה וַאֲכָלָ֗הּ א֤וֹ מָכֹר֙ לְנׇכְרִ֔י
> **שמות כב:ל:** וּבָשָׂר בַּשָּׂדֶה טְרֵפָה לֹא תֹאכֵלוּ לַכֶּלֶב תַּשְׁלִכוּן אֹתוֹ

Pure eating evaluation for `MeatPortion` across all species categories, parts, and `ShechitaStatus`es
(Rule A exhaustive, zero wildcards).
- Kosher-slaughtered *behemah*/*chayah* *shalil* (*ben pekua*, SA YD 13:2 / 87:7) inherits `.kosher` -> `.kosherSpeciesExcluded`,
  whereas *shalil* from a `.neveilah`/`.treifah` mother is forbidden *D'Oraisa*.
- Fish (`dagTahor`) and locusts (`chagavTahor`) require no *shechitah* (YD 13:1).
- Human blood (`human .blood`) is delegated to SA & Rema YD 66:10 rather than YD 79:1 flesh. -/
def seif_79_1_nonKosherAndHumanFlesh (m : MeatPortion) : FleshEatingOutcome :=
  match m with
  | .behemahTemeah part =>
    match part with
    | .flesh | .shalilFetus | .nonFleshStructural | .blood => .nonKosherFlesh .doraisa
  | .human part =>
    match part with
    | .flesh => .humanFlesh .doraisa
    | .blood => .humanBloodDelegatedToSiman66
  | .dagTahor part =>
    match part with
    | .flesh | .blood => .kosherSpeciesExcluded
  | .chagavTahor part =>
    match part with
    | .flesh | .blood => .kosherSpeciesExcluded
  | .behemahTehorah sp part st =>
    match sp, part with
    | .shor, .flesh | .seh, .flesh | .ez, .flesh
    | .shor, .shalilFetus | .seh, .shalilFetus | .ez, .shalilFetus
    | .shor, .nonFleshStructural | .seh, .nonFleshStructural | .ez, .nonFleshStructural
    | .shor, .blood | .seh, .blood | .ez, .blood =>
      evalKosherSpeciesShechitaStatus st
  | .chayahTehorah part st =>
    match part with
    | .flesh | .shalilFetus | .nonFleshStructural | .blood =>
      evalKosherSpeciesShechitaStatus st
  | .ofTahor part st =>
    match part with
    | .flesh | .blood | .eggFinished | .eggUnfinishedYolkOnly | .eggUnlaid _ =>
      evalKosherSpeciesShechitaStatus st

/-- Alias for [`seif_79_1_nonKosherAndHumanFlesh`]. -/
abbrev evalFleshEating := seif_79_1_nonKosherAndHumanFlesh

end Seif01

/-! ## Compose Layer — Pure Siman 79 Evaluator -/

export Seif01 (seif_79_1_nonKosherAndHumanFlesh evalFleshEating)

end HalachaLib.YorehDeah.Siman79
