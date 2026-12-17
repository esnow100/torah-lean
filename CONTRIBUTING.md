# Contributing & Quality Guardrails (`torah-lean`)

Every contribution to `torah-lean` must satisfy both **Halachic fidelity** and **Lean 4 formal-verification rigor**. These rules exist to prevent silent permissiveness leaks, normative-tier downgrades, misattributed citations, and stale audits.

---

## 1. Compiler & CI Guardrails (Enforced Automatically)

1. **Zero Warnings (`-DwarningAsError=true`):**
   Configured in `lakefile.toml` (`moreLeanArgs = ["-DwarningAsError=true"]`). Unused variables, unused fields, linter warnings, and `sorry` warnings fail both local builds and CI.
2. **Automatic Full-Environment Axiom Audit (`Tests/AxiomAndShitaAudit.lean`):**
   Every `lake build` scans **all** theorems and definitions (public and private) under `HalachaLib` and `Tests` via `Lean.collectAxioms`. No manual allowlist is required—any `sorryAx`, `Lean.trustCompiler`, or custom `axiom` anywhere in the project fails compilation immediately.
3. **Exhaustive & Golden-Se'if Test Harness (`Tests/ExhaustiveHarness.lean`):**
   CI runs `lake exe ExhaustiveHarness` to exhaustively sweep all finite input combinations and boundary volumes (`0`, `59`, `60`, `61`, multi-issur mixtures), asserting **zero empty citation receipts**, exact agreement between `DisputeTree` and typeclass evaluators, and golden cases tied directly to each se'if.
4. **Manifest Consistency:**
   Keep `lake-manifest.json` package metadata aligned with `lakefile.toml`.

---

## 2. Primary-Source Modeling Pattern (Mandatory)

### Rule 0 — One Se'if = One Lean Function, With Verbatim SA/Rema Text on Top
Never bundle multiple *se'ifim* (or multiple *simanim*) into one monolithic evaluator without first defining dedicated per-se'if functions:
- **1 Se'if = 1 Lean Function:** Each modeled se'if of *Shulchan Aruch* / *Rema* must have its own named Lean function (e.g., `seif_87_3_species`, `seif_87_10_saltedStomachMilkRennet`, `seif_92_2_dropOnPiece`, `seif_92_4_chanan`, `seif_98_9_distinctIssurim`, `seif_99_5_einMevatlin`, `seif_100_1_beryah`, `seif_103_5_einoBenYomo`, `seif_103_6_charifEinoBenYomo`).
- **Verbatim Hebrew Source Above Every Function:** Directly above each se'if function, the `/-- ... -/` doc-comment MUST quote the **verbatim Hebrew text** of the *Shulchan Aruch* and *Rema* (and the relevant *Shach* / *Taz* gloss when modeled).
- **Why:** Putting the exact Hebrew text immediately above its corresponding function makes omitted clauses (*"לא ניער כלל"*, *"ולשאר כל אדם מותר"*, *"עד דאיכא ששים"*, *"אינו אוסר תערובתו"*), inverted *shita* attributions (*"הכרעת עצמו בב״י"*), and misattributed *Rema* glosses (*"הגה:"*) immediately visible during review.
- Top-level evaluators compose these per-se'if functions cleanly.

### 3-Tier TCB Layout (`Spec / Text / Proofs`) & 4th-Tier `Lomdus/`
Every Shulchan Aruch Siman is strictly separated into three one-way-imported tiers so a *Talmid Chacham* can audit each se'if in ~30–50 lines of pure Lean without reading proof plumbing or prose:
- **`HalachaLib/Spec/YorehDeah/SimanNN.lean` (Tier 1 — Human Halachic TCB):** Pure domain types, atomic *machlokes* typeclasses, and Rule 0 per-se'if functions inside `SeifMM` namespaces with verbatim Hebrew SA/Rema directly above each function. Zero string literals, zero proofs.
- **`HalachaLib/Text/YorehDeah/SimanNN.lean` (Tier 2 — Display & Citation Layer):** `.pretty` formatters, `DisputeMeta` cards, `SourceAnchor` primary-source cards, and scope boundaries. Audited separately for text-vs-code drift.
- **`HalachaLib/Proofs/YorehDeah/SimanNN.lean` (Tier 3 — Kernel-Checked Proof & Receipt Layer):** Constructive `Type`-valued derivations, trace-guided `DisputeTree`s, 4-part `PsakReceipt` entrypoints, and all Rule B soundness/safety/monotonicity theorems.
- **`HalachaLib/YorehDeah/SimanNN.lean`:** Thin umbrella re-export.
- **`HalachaLib/Lomdus/` (Tier 4 — Pluggable Conceptual Models):** Optional modules encoding competing *ta'amei ha'din* / *chakiros* (e.g., Rashi *moshach ta'am* vs. Rambam *bein ha'shinayim* in `Siman89WaitingModels.lean`) over a shared physical *metzius*, with kernel-checked *nafkah minah* comparison theorems.

CI also enforces the one-way `Spec/ -> Proofs/` boundary and Rule A wildcard linting via `./ci/audit_guards.sh --self-test && ./ci/audit_guards.sh`, plus `lake exe AskPsak --smoke`.

---

## 3. Structural Lean 4 Rules (Preventing Entire Bug Classes)

### Rule A — Illegal States Unrepresentable & No Wildcard Catch-Alls (`_`)
- Reject biologically or halachically nonsensical inputs at **compile time** in `Ontology.lean` (e.g., `MammalKind` for milk sources—no fish/chicken milk; species-specific `MeatPortion` parts—no cow eggs or chicken fetuses; `CookingMethod` on `.cook`—no cold cooking).
- Never write `| _ => .notApplicable` or `| _ => .mutar` over core domain sum types in evaluators. Exhaustive matching turns every newly added variant into a compile-time review checkpoint.

### Rule B — Four Mandatory Invariant Classes for Every New Module
Every halachic evaluator MUST ship with kernel-checked theorems covering all four classes (not just happy-path examples):

1. **Adversarial Safety Invariants:**
   Prove that intrinsically forbidden inputs (e.g., `behemahTemeah`, `.human` flesh, `companion = .nonKosherIssur _`, `Beryah` **at any volume including `0`**) can **never** resolve to `MUTAR`—regardless of *shita* or context.
2. **Monotonicity / No-Downgrade Invariants:**
   Prove that adding an aggravating factor can **never** reduce `floorRuling.severity`:
   - deliberate nullification (YD 99:5)
   - `isCharif := true` (YD 96)
   - `hasActualResidueBein := true` (YD 95)
   - `stirring := .stirredLaterOnly` vs. `.stirredOrCoveredInitially` (YD 92)
3. **Tier-Ceiling & Boundary Invariants:**
   Prove that purely Rabbinic mechanisms can **never** emit `.assur .doraisa`, and prove exact behavior at `volume = 0` (e.g., `rennet_zero_vol_always_mutar`, `beryah_never_nullified_at_any_volume` without `h_pos`).
4. **Metadata, Receipt & Dispute-Resolution Consistency:**
   - Every `.assur t` in `PsakResult` must have a matching `(issur, t)` in `activeIssurim` (`combineVerdicts_assur_has_activeIssur`).
   - Every position in a non-empty `combineVerdictTrees` resolution must have **non-empty `receipts`** (`combineVerdictTrees_nonempty_receipts`).
   - Dispute sensitivity checks must compare `PsakResult.outcomeKey` (both `ruling` **and** `posekBoundaries`), not `ruling` alone.

### Rule C — Never Return Global `MUTAR` from a Single-Topic Module
Every halachic topic module returns `ScopedVerdict` (`.notApplicable`, `.applies`, or `.needsPosek`), composed with baseline *issurim* (`BasicKashrus`) through `combineVerdicts`. Never wrap a standalone single-topic evaluator as a final practical ruling if its inputs can carry non-kosher items.

---

## 4. Halachic Fidelity Review Checklist (Per PR / New Siman)

Before opening a PR that adds or modifies halachic rules, verify every item:

- [ ] **1 Se'if = 1 Function + Verbatim Text:** Each modeled se'if has its own function with verbatim Hebrew *Shulchan Aruch* / *Rema* (and key *Shach* / *Taz*) text directly above it.
- [ ] **SA vs. Rema vs. Nosei Keilim Attribution:** Distinguish *Mechaber* (SA) from *Rema* (`הגה:`), and verify *Shach* / *Taz* / *Beis Yosef* sides against the primary text.
- [ ] **Normative Tier Checked:** Explicitly distinguish *D'Oraisa* vs. *D'Rabbanan* vs. *Hanhagah*/*Minhag*, and separate **cooking** vs. **eating (cooked vs. cold)** vs. **hana'ah**.
- [ ] **Context & Action Separated:** Never overload a single `lchatchila`/`bdieved` flag to mean both "asking before cooking/mixing" and "eating already-cooked/already-mixed food" (YD 99:5, YD 103:5).
- [ ] **60× Limits & Volume-0 Edge Cases Checked:** Include exact `Nat` 60× thresholds wherever the text specifies a 60× *shiur*, and explicitly test `volume = 0` (including *Beryah* at volume 0 vs. zero forbidden rennet/drop).
- [ ] **All Components Evaluated:** In multi-part incidents (e.g., *Chanan* drop on a piece inside a pot), evaluate both the hit piece (`evalChananHitPiece`) and the rest of the pot (`evalChananRestOfPot`) across all stirring states and *shitos*.
- [ ] **Exhaustive & Golden Harness Updated:** Add golden se'if assertions and exhaustive checks to `Tests/ExhaustiveHarness.lean` and run:
  ```bash
  lake build
  lake exe AxiomAndShitaAudit
  lake exe ExhaustiveHarness
  ```
