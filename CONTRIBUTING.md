# Contributing & Quality Guardrails (`torah-lean`)

Every contribution to `torah-lean` must satisfy both **Halachic fidelity** and **Lean 4 formal-verification rigor**. These rules exist to keep human audit units tiny (~10–25 lines per Se'if), prevent silent permissiveness leaks, prevent citation drift, and enforce zero-trust mechanical verification.

---

## 1. The 3-Tier Architecture (Enforced by CI & Agent Skills)

Every Siman is split into three distinct audit tiers:

```text
HalachaLib/
├── Ontology.lean                    # Tier 1: Shared physical Cheftza types ONLY (~97 lines, zero strings)
├── Spec/<Chelek>/SimanXX.lean       # Tier 1: Pure Halachic Law (~250-400 lines, Talmid Chacham audit)
├── Text/Ontology.lean               # Tier 2: Shared .pretty & scenario-fact formatters
├── Text/<Chelek>/SimanXX.lean       # Tier 2: SourceAnchor cards, DisputeMeta labels, .pretty (LLM/engineer audit)
├── Proofs/<Chelek>/SimanXX.lean     # Tier 3: Constructive derivations, theorems, PsakReceipt builders (Lean kernel ONLY)
└── <Chelek>/SimanXX.lean            # Thin re-export barrel (import Spec + Text + Proofs)
```

### One-Way Import Boundaries
- **`Spec/`** may import ONLY `HalachaLib.Core`, `HalachaLib.Ontology`, and other `HalachaLib.Spec.*` modules — **NEVER** `Text/`, `Proofs/`, `Tests/`, or `Cli/`.
- **`Text/`** may import `Core`, `Ontology`, `Text.*`, and `Spec.*` — **NEVER** `Proofs/`, `Tests/`, or `Cli/`.
- **`Proofs/`** imports `Spec.*` and `Text.*` (never `Tests/` or `Cli/`).

### `Ontology.lean` vs. Siman-Local Types
- Put **shared physical *cheftza* vocabulary** ("what is on the kitchen counter": `AnimalKind`, `AnimalPart`, `UnlaidEggState`, `MilkSubstance`, `CookingMethod`, `MixtureAction`) in `HalachaLib/Ontology.lean` (or topic-scoped `Ontology/<Topic>.lean` as new *chalakim* are added).
- Put **Siman-specific halachic classifications** ("which bucket this Siman assigns it to": e.g., `MeatBasarClass`, `MilkTier`, `RennetOutcome`) inside `HalachaLib/Spec/<Chelek>/SimanXX.lean`.
- Never pollute Lean sum types with unbounded real-world product names (`oatMilk`, `microwave`). Map concrete modern *metzius* to finite Shulchan Aruch *gadarim* using `MetziusMapping` (`.exactGeder`, `.justifiedAbstraction`, `.contestedSafek`).

### Verbatim Primary Hebrew Required Over Every Se'if
- Every `namespace SeifNN` block in `Spec/` MUST quote the **exact verbatim Hebrew** of *Shulchan Aruch* and *Rema* (and relevant *Shach* / *Taz* quotes when contested), fetched from primary sources — **NEVER written from memory**.
- Keep each `namespace SeifNN` pure and tiny (~6–25 lines of Lean): zero string literals, zero `SourceAnchor` definitions, zero `.pretty` formatters, zero proofs.

---

## 2. Automated Compiler & CI Guardrails

1. **Zero Warnings (`-DwarningAsError=true`):**
   Configured in `lakefile.toml`. Unused variables, linter warnings, and `sorry` fail builds immediately.
2. **Automatic Full-Environment Axiom Audit (`Tests/AxiomAndShitaAudit.lean`):**
   Every `lake build` scans **all** theorems and definitions across `HalachaLib`, `Tests`, **and `Cli`** via `Lean.collectAxioms`, guaranteeing `0 sorry`, `0 trustCompiler`, and `0 custom axioms`.
3. **Static TCB & Boundary Guard Script (`./ci/audit_guards.sh`):**
   - **Check 1:** Bans `sorry`, `admit`, `axiom`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `unsafe`, `partial`, `native_decide`, `lcProof`, `ofReduceBool`, `ofReduceNat`, `trustCompiler` across `HalachaLib/`, `Tests/`, and `Cli/`.
   - **Check 2:** Enforces one-way import boundaries (`Spec/` never imports `Proofs/`/`Tests/`/`Cli/`; `Text/` never imports `Proofs/`/`Tests/`/`Cli/`).
   - **Check 3:** Mechanical **Rule A** wildcard-match lint on core domain sum types.
   - **Check 4:** Deterministic per-`SeifNN` SHA-256 hash manifest (`--manifest` / `--manifest-json`).
   - **Check 5:** Verifies `Tests/GoldenTeshuvos.lean` is wired and clean.
4. **CLI & Schema v1 JSON Verification (`lake exe AskPsak --smoke` + `jq`):**
   Validates every preset renders deterministic Markdown and RFC 8259 Schema v1 JSON.

---

## 3. Structural Halachic Rules

- **Rule A — Zero Wildcard Catch-Alls (`_ =>`) on Core Domain Sum Types:** Every variant of `AnimalKind`, `AnimalPart`, `MilkSubstance`, `CookingMethod`, `MixtureState`, `MixtureAction`, `DropIssurKind`, `FlavorKind`, `CheeseRennet`, `UnlaidEggState`, `RulingContext`, `KosherLivestock`, `IngredientStatus`, `TransferredFlavor` must be matched explicitly so new variants trigger compile-time errors instead of silent `MUTAR` leaks.
- **Rule B — Four Mandatory Kernel-Checked Theorem Classes in `Proofs/`:**
  1. Adversarial safety invariants (intrinsically forbidden inputs never evaluate to `MUTAR`).
  2. Monotonicity / no-downgrade invariants (aggravating factors never lower severity).
  3. Tier-ceiling invariants (purely Rabbinic mechanisms never emit `D'Oraisa`).
  4. Soundness, trace-equivalence (`*Tree_eval`), *L'Kuli Alma* universality, and `PosekBoundary` preservation (`isNeedsPosek` equivalence).
- **Rule C — Scoped Verdicts & Anti-Overclaiming Receipts:** Single-topic modules return `ScopedVerdict` (`.notApplicable`, `.applies`, `.needsPosek`), never unqualified `MUTAR`. Multi-module receipts surface `ASSUR [FLOOR: <ProhibitionSeverity>]`, `MUTAR [SCOPED — checked domains only]`, or `POSEK BOUNDARY [Formal Floor: ...]`, preserving all active `IssurFinding`s and `DoraisaRung`s.

---

## 4. Repository Agent Skills (`.agents/skills/`)

Contributors and coding agents MUST follow the bundled skills:
- **[`.agents/skills/siman-authoring/SKILL.md`](.agents/skills/siman-authoring/SKILL.md)** — Authoring or upgrading a Siman in the 3-tier `Spec/` + `Text/` + `Proofs/` architecture.
- **[`.agents/skills/text-drift-audit/SKILL.md`](.agents/skills/text-drift-audit/SKILL.md)** — Auditing Tier-2 `Text/` strings, `SourceAnchor`s, and `DisputeMeta` cards against `Spec/` and `docs/sources/YD_anchors.md`.
- **[`.agents/skills/halacha-boundary-audit/SKILL.md`](.agents/skills/halacha-boundary-audit/SKILL.md)** — Running a blind adversarial 6-part *Kushyos* + Lean TCB audit before merging.

---

## 5. Pre-PR Verification Commands

```bash
./ci/audit_guards.sh --self-test
./ci/audit_guards.sh
lake build
lake exe AxiomAndShitaAudit
lake exe AskPsak --smoke
```
