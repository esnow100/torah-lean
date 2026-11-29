# Contributing & Quality Guardrails (`torah-lean`)

Every contribution to `torah-lean` must satisfy both **Halachic fidelity** and **Lean 4 formal-verification rigor**. These rules exist to prevent silent permissiveness leaks, normative-tier downgrades, and stale audits.

---

## 1. Compiler & CI Guardrails (Enforced Automatically)

1. **Zero Warnings (`-DwarningAsError=true`):**
   Configured in `lakefile.toml` (`moreLeanArgs = ["-DwarningAsError=true"]`). Unused variables, unused fields, linter warnings, and `sorry` warnings fail both local builds and CI.
2. **Automatic Full-Environment Axiom Audit (`Tests/AxiomAndShitaAudit.lean`):**
   Every `lake build` scans **all** theorems and definitions (public and private) under `HalachaLib` and `Tests` via `Lean.collectAxioms`. No manual allowlist is required—any `sorryAx`, `Lean.trustCompiler`, or custom `axiom` anywhere in the project fails compilation immediately.
3. **Manifest Consistency:**
   Keep `lake-manifest.json` package metadata aligned with `lakefile.toml`.

---

## 2. Structural Lean 4 Rules (Preventing Entire Bug Classes)

### Rule A — No Wildcard Catch-Alls (`_`) on Core Domain Sum Types
Never write `| _ => .notApplicable` or `| _ => .mutar` over `AnimalKind`, `AnimalPart`, `MilkSubstance`, `FlavorKind`, `MixtureAction`, or `DropIssurKind` in evaluators.
- **Why:** When a new variant is added (e.g., `.human`, `.ofTamei`, `.nonKosherIssur`), exhaustive pattern matching turns every unhandled evaluator into a **compile-time error** instead of a silent `MUTAR` leak.

### Rule B — Four Mandatory Invariant Classes for Every New Module
Every halachic evaluator MUST ship with kernel-checked theorems covering all four classes (not just happy-path examples):

1. **Adversarial Safety Invariants:**
   Prove that intrinsically forbidden inputs (e.g., `behemahTemeah`, `.human` flesh/blood, `companion = .nonKosherIssur _`, `Beryah`) can **never** resolve to `MUTAR`—regardless of *shita* or context.
2. **Monotonicity / No-Downgrade Invariants:**
   Prove that adding an aggravating factor can **never** reduce `floorRuling.severity`:
   - `intentionalNullification := true` (YD 99:5)
   - `isCharif := true` (YD 96)
   - `hasActualResidueBein := true` (YD 95)
   - `stirredOrCovered := false` (YD 92)
   *(Example: [`intentional_nullification_never_weakens_pot_ruling`](HalachaLib/YorehDeah/Taaruvos.lean) makes it mathematically impossible to downgrade a `< 60×` D'Oraisa mixture to D'Rabbanan.)*
3. **Tier-Ceiling Invariants:**
   Prove that purely Rabbinic mechanisms can **never** emit `.assur .doraisa`:
   - Cold (uncooked) meat + dairy mixtures (`cold_mixture_never_basar_bechalav_doraisa`, `uncooked_meat_dairy_companion_never_doraisa`)
   - *Chanan* on *She'ar Issurim* when `restOfPotVol ≥ 60 * dropVol` (`chanan_shear_issur_with_60x_against_drop_never_doraisa`)
   - Pure *Mar'is Ayin* rules (`applyMarisAyin`)
4. **Metadata & Dispute-Resolution Consistency:**
   - Every `.assur t` in `PsakResult` must have a matching `(issur, t)` in `activeIssurim` (`combineVerdicts_assur_has_activeIssur`).
   - Dispute sensitivity checks must compare `PsakResult.outcomeKey` (both `ruling` **and** `posekBoundaries`), not `ruling` alone.

### Rule C — Never Return Global `MUTAR` from a Single-Topic Module
Every halachic topic module returns `ScopedVerdict` (`.notApplicable`, `.applies`, or `.needsPosek`), composed with baseline *issurim* (`BasicKashrus`) through `combineVerdicts`. Never wrap a standalone single-topic evaluator as a final practical ruling if its inputs can carry non-kosher items.

---

## 3. Halachic Fidelity Review Checklist (Per PR / New Siman)

Before opening a PR that adds or modifies halachic rules, verify every item:

- [ ] **Primary Sources Verified:** Every branch cites the exact *Shulchan Aruch*, *Rema*, and relevant *Nosei Keilim* (*Shach*, *Taz*, *Pri Megadim*), matching the actual physical mechanism (e.g., knife cutting in YD 96:1 vs. pot cooking in Rema YD 95:2 / 96:4).
- [ ] **Normative Tier Checked:** Explicitly distinguish *D'Oraisa* vs. *D'Rabbanan* vs. *Hanhagah*/*Minhag*, and separate **cooking** vs. **eating (cooked vs. cold)** vs. **hana'ah**.
- [ ] **Context Checked:** Explicitly distinguish *L'Chatchila* vs. *B'Dieved* (and *Hefsed Merubah* / *Sha'as HaDchak* → `ScopedVerdict.needsPosek`).
- [ ] **All Components Evaluated:** In multi-part incidents (e.g., *Chanan* drop on a piece inside a pot), distinguish the ruling on the hit piece (`evalChananHitPiece`) from the rest of the pot (`evalChananRestOfPot`).
- [ ] **No Unused Parameters:** Every field in a scenario struct (e.g., `ctx`, `hefsedMerubah`, `cookedWithCompanion`) must actually affect evaluation or be removed.
- [ ] **CLI & Golden Scenarios Updated:** Add representative scenarios (including *machlokes* splits and *Posek* boundaries) to `Tests/AxiomAndShitaAudit.lean` and run:
  ```bash
  lake build
  lake exe AxiomAndShitaAudit
  ```
