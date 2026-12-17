---
name: halacha-boundary-audit
description: Blind adversarial Halacha and Lean 4 TCB boundary audit protocol for torah-lean. Encodes Phase 1 and Phase 3 audit lessons (verbatim Hebrew mismatch on YD 87:5 me'orah b'gidin, M'Mah Nafshach drop, PotBitul Kares downgrade & lock misattribution, CLI silent-default MUTAR, contestedSafek & empty-scope PosekBoundary enforcement, and Cli/ TCB coverage) into a repeatable 6-part audit checklist.
---

# Halacha & Lean Boundary Audit Skill (`torah-lean`)

Use this skill to perform a **blind adversarial audit** of any new or upgraded Siman, core engine change, CLI subcommand, or receipt pipeline in `torah-lean`.

> [!IMPORTANT]
> **Mindset:** Assume the code compiles with 0 `sorry` and passes all happy-path tests — and still hides a halachic misrepresentation, a silent derivation drop, a severity downgrade, a CLI silent-`MUTAR` default, or a boundary-value bug. Your job is to break the specification with *kushyos* (counterexamples) before any *Talmid Chacham* or user sees it.

---

## Historical Failure Modes This Protocol Exists to Catch

Every check below traces directly to a real bug caught during our Phase 1, Phase 3, and verbatim-Hebrew audits:

| Bug ID | What Went Wrong | Root Cause | Permanent Guard |
|---|---|---|---|
| **Verbatim Hebrew Inversion (YD 87:5)** | Formalizing YD 87:5 from memory ruled `מעורה בגידין` (with white+yolk) `ASSUR` *L'Kuli Alma* under SA — when verbatim SA 87:5 actually **permits** it (`"אף על פי שהיא מעורה בגידים — מותר לאכלה בחלב"`) and the prohibition is **Shach s.k. 10 & Taz/Maharshal**! | Modeling from memory without fetching & pinning verbatim Hebrew SA/Rema/Shach/Taz directly above each `namespace SeifNN`. | Mandatory verbatim Hebrew quotes above every `SeifNN` in `Spec/` fetched from primary sources before writing code. |
| **P1-H1** (*M'Mah Nafshach* Drop) | Chicken + raw whey collapsed *L'Kuli Alma* and naive derivation intersection dropped Siman 87's derivation. | Filtering derivations by exact equality discarded differing-but-convergent module proofs. | `mergeDerivationLists` wraps differing convergent proofs in `Core.kuli_alma_convergence`. |
| **P1-H2** (`needsPosek` Severity) | `needsPosek` flattened `Kares` or fabricated `.lav` from coarse `.doraisa`. | Missing `DoraisaRung.unspecified` floor and storing coarse `Ruling`. | `effectiveFloorSeverity` + `DoraisaRung.unspecified` + `deriveStatusTier_preserves_assur_floor`. |
| **P1-H3** (*Mar'is Ayin* Rationale & Disputes) | Hardcoded *Heker* rationale on unrelated branches; single-`Option DisputeSide` omitted consulted axes. | Coarse `if` string and `Option` instead of `List DisputeSide`. | Exhaustive rationale match + `disputesUsed : List DisputeSide`. |
| **P1-H4** (`rennetVol = 0`) | Zero forbidden rennet with `permittedAloneSufficient = .vadaiFalse` ruled `ASSUR D'Oraisa`. | Checked `hasPermittedCoagulantAlso` before `rennetVol == 0`. | Always check zero forbidden volume FIRST. |
| **P3-H1** (`PotBitul` *Kares* Downgrade & Lock Misattribution) | Pork before Blood in a pot downgraded `Dam [Kares]` to `Lav`; a Rabbinic *Beryah* with nullified Blood emitted `Dam [Kares]` under `SA.YD.100.1.beryah`! | `primaryForbiddenIssur` picked first `.doraisa` by list order; locks used all `forbItems` instead of `lockedItems`. | Rank `primaryForbiddenIssur` by `ProhibitionSeverity.rank`; check `< 60×` first (all forbidden findings active); attribute `≥ 60×` locks strictly to `lockedItems`. |
| **P3-H2** (`Cli/AskPsak` Silent `MUTAR`) | `--meat-part egg_unlaid --attached-to-gidin true` defaulted `--meat-kind` to **cow** → `MUTAR [SCOPED]`; `--meat-part egg_finished --attached-to-gidin true` silently dropped the flag → `MUTAR [SCOPED]`. | Permissive default species & silently ignored flags. | Require explicit compatible `--meat-kind` for egg parts; exit `1` on any unused/incompatible flag. |
| **P3-H3** (`.contestedSafek` Top-Line `MUTAR`) | A `.contestedSafek` `MetziusMapping` added a footer taint reason but kept `status = mutar_scoped` and `posek_boundaries = []`. | `withMetziusMappings` updated `taintReasons` without updating `posekBoundaries` & `status`. | Append `PosekBoundary` + recompute `deriveStatusTier`; proved `withMetziusMappings_contested_never_mutarScoped`. |
| **P3-H4** (Empty Scope `MUTAR`) | `composeCompoundReceipt` / empty `KitchenScenario` emitted untainted `MUTAR [SCOPED]` with zero checked domains. | Empty `moduleTrees` folded to `emptyCertifiedPsak` (`.mutar`). | Empty `moduleTrees` or `checkedDomains` forces taint + `PosekBoundary`; proved `composeCompoundReceipt_empty_never_mutarScoped`. |
| **P3-H5** (`Cli/` TCB Blind Spot) | `Cli/AskPsak.lean` was excluded from both `ci/audit_guards.sh` and `Tests/AxiomAndShitaAudit.lean`. | Scanners checked only `HalachaLib/` and `Tests/`. | `Cli/AskPsakLib.lean` imported in `AxiomAndShitaAudit` (`isProjectDecl` includes `Cli`) and `Cli/` scanned by `ci/audit_guards.sh`. |
| **PR5-Audit** (14 Primary-Source & Boundary Fixes) | Grouped `SeifXX_YY` hid: SA 98:9 distinct *issur* tier conflation, 2-state vs. 3-state *Chanan* (Rema 92:2 `neverStirredOrCovered` & 92:4 non-*davuk*), overloaded `lchatchila`/`bdieved` on YD 99:5 & 103:5, missing 60× utensil limits, `volume > 0` dropping zero-vol *Beryah*, Rema 66:10 human blood in mixtures, cold beef + almond milk forcing `.cooked .fire`, and inverted Shach/Mechaber *posek* sides. | Bundling multiple se'ifim into one function and relying on memory instead of verbatim Hebrew + exhaustive sweeps. | Strict Rule 0 (`1 se'if = 1 Lean function`, zero grouped `SeifXX_YY`), species-typed `Ontology.lean`, and `lake exe ExhaustiveHarness` (2.7M+ assertions). |

---

## The 6-Part Adversarial Audit Protocol

Execute all 6 parts sequentially on the target module(s) and report findings ranked `CRITICAL` / `HIGH` / `MEDIUM` / `LOW`.

### Part 1 — *Kushyos* (Spec Pentesting & Verbatim Hebrew Check)
1. **Verbatim Primary-Text Comparison:** Read every `namespace SeifNN` in `HalachaLib/Spec/` side-by-side with its verbatim Hebrew *Shulchan Aruch* & *Rema* quote (and key *Shach* / *Taz* commentaries). Verify every condition, polarity (permit vs. forbid!), action-vs-context split (never overload `lchatchila`/`bdieved`), and *machlokes* attribution matches the Hebrew text. Confirm ZERO grouped `SeifXX_YY` blocks exist.
2. **Zero & Exact-Threshold Boundaries:** Test `0` on EVERY volume parameter (`rennetVol = 0`, `dropVol = 0`, `pieceVol = 0`, `restOfPotVol = 0`, `Beryah` at `volume = 0`, utensil 60× volumes) crossed with EVERY flag (`vadaiFalse`, `isBeryah`, `isSoleMaamid`, `PotQueryKind`, `UtensilQuery`, `hefsedMerubah`); test `60*n - 1`, `60*n`, `60*n + 1`; test multi-ingredient list-order permutations (e.g., Pork before Blood vs. Blood before Pork; nullified *D'Oraisa* + failing *D'Rabbanan*).
3. **Missing SA *Gadarim* & Full Action × Context Matrix:** Check what distinctions in the Hebrew text cannot be expressed by the `*Geder` types; cross-check `cook`, `eat (cooked/cold)`, and `benefit` under both `lchatchila` and `bdieved`.
4. **CLI & Intake Edge Cases:** Test omitted flags, misspelled flags, incompatible species×part pairs, and extra flags on `Cli/AskPsak` — verify every invalid/ambiguous invocation exits non-zero rather than defaulting to `MUTAR`.

### Part 2 — Citation-Drift & Constructive-Derivation Soundness Check
1. **Zero Post-Hoc Citation Tables:** Confirm no `intrinsicCitation`-style parallel guesser exists; citations come strictly from constructive `*Deriv` constructors, and every position carries non-empty receipts (`combineVerdictTrees_nonempty_receipts`).
2. **Step-Appropriate Anchors:** Verify Step-1 intermediate transfer nodes use neutral transfer anchors (not Step-2 `*_cold`/`*_bdieved` verdict anchors).
3. **Complete `disputesUsed` & Strong Soundness:** Verify every consulted axis is recorded in `disputesUsed : List DisputeSide`, and every `derive*_eq_eval` theorem asserts BOTH `floorRuling` AND `isNeedsPosek` equivalence.

### Part 3 — *M'Mah Nafshach* & Multi-Shita Collapse Check
1. Test convergent branches (e.g., chicken + raw whey, cold beef + raw whey, *D'Oraisa* short-circuiting) — confirm zero dropped module derivations and `Core.kuli_alma_convergence` wrapping.
2. Confirm positions differing in `IssurId`, `DoraisaRung`, or `PosekBoundary` NEVER collapse.
3. Confirm `branchCount = 0` on settled paths (no unnecessary `Core.kuli_alma_convergence` on irrelevant disputes) and `canonicalProfiles` covers every new dispute axis.

### Part 4 — Anti-Overclaiming & Severity-Rung Dominance Check
1. Confirm `Dam [Kares]` dominates `Lav` and `Issur Aseh` regardless of ingredient/module order.
2. Confirm `.contestedSafek` mappings AND empty `moduleTrees`/`checkedDomains` ALWAYS surface `.needsPosek` + non-empty `taintReasons` (NEVER `.mutarScoped`).
3. Confirm `diffReceipts` catches status, finding, dispute, boundary, scope, mapping, taint, and derivation divergences.

### Part 5 — Mechanical 3-Tier TCB & Boundary Audit
1. **3-Tier One-Way Import Discipline:**
   - `HalachaLib/Spec/**` has ZERO imports from `Text/`, `Proofs/`, `Tests/`, or `Cli/`, and ZERO string literals/anchors/proofs in code.
   - `HalachaLib/Text/**` has ZERO imports from `Proofs/`, `Tests/`, or `Cli/`.
2. **Zero Trust-Bypass Mechanisms (Across `HalachaLib/`, `Tests/`, AND `Cli/`):**
   No `sorry`, `admit`, `axiom`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `unsafe`, `partial`, `native_decide`, `lcProof`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`.
3. **Run All Automated Gates:**
   ```bash
   ./ci/audit_guards.sh --self-test
   ./ci/audit_guards.sh
   lake build
   lake exe AxiomAndShitaAudit
   lake exe ExhaustiveHarness
   lake exe AskPsak --smoke
   ```

### Part 6 — *Metzius* → *Geder* Bridge & *Teshuvah* Readability Review as a *Rav*
Read rendered Markdown & JSON receipts end-to-end: verify clean non-misleading `scenarioFacts` (no irrelevant 60× thresholds on locked pots; hit-piece `ASSUR` status clearly visible on *Chanan* rest-of-pot receipts), honest `uncheckedDomains`, accurate *Metzius* → *Geder* bridge entries, and fluent *Shakla v'Tarya* progression.

---

## Audit Report Output Format
1. **Executive Verdict:** `PASS` / `PASS WITH MINOR NOTES` / `FAIL (BLOCKERS FOUND)`
2. **Findings Ranked `CRITICAL` → `HIGH` → `MEDIUM` → `LOW`:** Each with `ID`, `File & Line`, `Concrete Counterexample (*Kushya*)`, `Halachic / TCB Impact`, and `Minimal Fix + Regression Theorem`.
3. **Confirmed Solid:** Areas explicitly pentested and verified clean.
4. **Mechanical Gate Summary:** `lake build`, `AxiomAndShitaAudit` counts, `./ci/audit_guards.sh`, `AskPsak --smoke`, and `jq` status.
