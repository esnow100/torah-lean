# `torah-lean` — Formalizing Halacha & *Lomdus* in Lean 4

> **Can AI + Lean 4 do for Halacha and Talmudic *Lomdus* what AlphaProof and Mathlib are doing for mathematics — with Anneal-grade auditability and proof-carrying *Teshuvos*?**

`torah-lean` is an experimental, zero-Mathlib Lean 4 library formalizing **Shulchan Aruch & Rema (*Yoreh De'ah*)** with:
- **Small, human-auditable per-Se'if specifications** (`Spec/`) with verbatim Hebrew *Shulchan Aruch* & *Rema* directly above ~10–25 lines of pure Lean law,
- **Deterministic, zero-LLM proof-carrying *Teshuvos*** (`PsakReceipt` — Markdown + RFC 8259 Schema v1 JSON + structural *Nafkah Minah* diffs),
- **Trace-guided *machlokes* resolution** (`DisputeTree` — zero $O(2^N)$ blowup, *M'Mah Nafshach* convergence),
- **Explicit *Posek* judgment boundaries** (*Asei Lecha Rav*) and honest TCB scope declarations (`ASSUR [FLOOR: ...]`, `MUTAR [SCOPED]`, `POSEK BOUNDARY`), and
- **Compile-time full-environment verification** (`780 theorems`, `1,872 definitions`, `0 sorry`, `0 trustCompiler`, `0 custom axioms`, `-DwarningAsError=true`).

> [!IMPORTANT]
> **Halachic Disclaimer:** This is a formal-methods and Torah-research project, **NOT** a tool for practical *psak* (*Halacha L'Ma'aseh*). Real-world halachic questions involve physical *metzius*, *minhag hamakom*, *hefsed merubah*, and rabbinic judgment that cannot be delegated to software. Always consult a qualified *Rav* / *Posek*.

---

## Quickstart (Zero Mathlib)

Requires [Lean 4 via `elan`](https://github.com/leanprover/elan) (`lean-toolchain` is pinned to `leanprover/lean4:v4.36.0`).

```bash
# 1. Static TCB, import-boundary, Rule A wildcard, and per-Seif hash guards
./ci/audit_guards.sh --self-test && ./ci/audit_guards.sh

# 2. Build everything with warnings-as-error + compile-time full-environment axiom audit
lake build

# 3. Run the axiom audit & multi-Siman showcase
lake exe AxiomAndShitaAudit

# 4. Run the deterministic Psak CLI (8 presets + structured queries in Markdown or JSON)
lake exe AskPsak --smoke
lake exe AskPsak --preset egg-meorah-bgidin --format md
lake exe AskPsak --preset egg-meorah-bgidin --format json | jq .
```

Expected verification banner:
```text
AXIOM AUDIT PASSED: 780 theorems and 1872 definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms).
ALL AUDIT GUARDS PASSED.
ASKPSAK SMOKE PASSED: 8/8 presets rendered valid Markdown and JSON.
```

---

## 3-Tier Audit Architecture (Inspired by Anneal)

Every Siman cleanly separates **Halachic Law**, **Human Text / Citations**, and **Machine Proofs** so each tier has a tiny, dedicated audit surface:

| Tier | Files | What Lives Here | Who Audits It |
|---|---|---|---|
| **1. Pure Law (`Spec/` + `Ontology.lean`)** | `HalachaLib/Ontology.lean` (97 lines), `HalachaLib/Spec/YorehDeah/Siman87.lean` (368 lines — 6–22 lines/Se'if) | Shared physical vocabulary (`Ontology.lean`), Siman-local halachic classifications, verbatim Hebrew SA & Rema, and pure exhaustive rule functions per `namespace SeifNN`. **Zero prose strings, zero citation cards, zero proofs.** | ***Talmid Chacham*** — *"Does this 15-line Lean function match the Hebrew Shulchan Aruch right above it?"* |
| **2. Text & Citations (`Text/`)** | `HalachaLib/Text/Ontology.lean` (87 lines), `HalachaLib/Text/YorehDeah/Siman87.lean` (242 lines) | `.pretty` formatters, `DisputeMeta` display labels, `SourceAnchor` citation cards (synced 100% verbatim with `docs/sources/YD_anchors.md`), and TCB scope lists. | **LLM / Engineer** — *"Do these English labels and citations match the Lean constructors and primary-source catalog?"* |
| **3. Proofs & Receipts (`Proofs/`)** | `HalachaLib/Proofs/YorehDeah/Siman87.lean`, `Taaruvos.lean`, `NatBarNat.lean`, `BasicKashrus.lean` | Constructive `Type`-valued derivations (`*Deriv`), soundness & trace-equivalence theorems, safety/monotonicity/tier-ceiling invariants, and `PsakReceipt` builders. | **Lean 4 Kernel ONLY** — as long as `AxiomAndShitaAudit` reports `0 sorry` and `0 custom axioms`, nobody needs to manually audit tactic proofs. |

```mermaid
flowchart TD
    Core["Core.lean<br/>(Normative Lattice, DoraisaRung, DisputeTree,<br/>PsakReceipt, MetziusMapping, diffReceipts)"]
    Ont["Ontology.lean<br/>(Shared physical Cheftza types:<br/>AnimalKind x AnimalPart, MilkSubstance, Action)"]
    Spec["Spec/ (Tier 1 — Talmid Chacham Audit)<br/>Verbatim Hebrew SA/Rema + isolated namespace SeifNN<br/>(Siman87, BasicKashrus, Taaruvos, NatBarNat)"]
    Text["Text/ (Tier 2 — Text-Drift Audit)<br/>SourceAnchor cards, DisputeMeta labels, .pretty<br/>(synced with docs/sources/YD_anchors.md)"]
    Proofs["Proofs/ (Tier 3 — Lean Kernel Only)<br/>Constructive Type-valued derivations,<br/>Soundness theorems, PsakReceipt builders"]
    Comp["CompoundPsak.lean & Cli/AskPsak<br/>(Multi-Siman Receipts, Metzius->Geder Bridge, CLI)"]
    Audit["AxiomAndShitaAudit + GoldenTeshuvos + ci/audit_guards.sh<br/>(780 theorems, 0 sorry, Rule A lint, Seif SHA-256 manifest)"]

    Core --> Spec
    Ont --> Spec
    Spec --> Text
    Text --> Proofs
    Spec --> Proofs
    Proofs --> Comp
    Comp --> Audit
```

### `Ontology.lean` vs. Siman-Local Types
- **`HalachaLib/Ontology.lean`** describes **what is physically on the kitchen counter** (shared across many *simanim* — e.g., `MeatPortion`, `UnlaidEggState`, `MilkSubstance`, `CookingMethod`, `MixtureAction`).
- **Siman-local types** inside `Spec/YorehDeah/SimanXX.lean` (e.g., `MeatBasarClass` and `MilkTier` in `Spec/YorehDeah/Siman87.lean`) describe **how that specific Siman classifies the object** (e.g., pork and cow blood are both `.excluded` under Siman 87 *Basar B'Chalav*, while Siman 79 and Siman 66 classify them as `D'Oraisa — Lav` and `D'Oraisa — Kares` respectively).

---

## Key Capabilities

### 1. Proof-Carrying 4-Part `PsakReceipt` (Zero LLM)
Every receipt emitted by `evalSiman87Receipt`, `evalPotBitulReceipt`, `evalChananReceipt`, `evalNatBarNatReceipt`, and `evalCompoundKitchenReceipt` is constructed directly from kernel-checked `Type`-valued derivations (eliminating citation drift by construction) and contains:
1. **Scenario (*Metzius*) + *Metzius* → *Geder* Intake Bridge (`MetziusMapping`):** Maps infinite real-world objects (e.g., `"oat milk"`, `"microwave"`, `"egg attached to sinews"`) to finite Shulchan Aruch *gadarim* tagged `.exactGeder`, `.justifiedAbstraction`, or `.contestedSafek` (which automatically sets a taint flag AND adds a `PosekBoundary`, proved by `withMetziusMappings_contested_never_mutarScoped`).
2. **Verified Ruling, Fine-Grained `DoraisaRung` & Constructive *Shakla v'Tarya* Proof Tree:** Preserves every active *shem issur* (`IssurFinding`) and Torah severity rung (`unspecified < issurAseh < lav < kares < misahBiyedeiShamayim < chenek < hereg < sereifah < sekilah`), using anti-overclaiming status tiers (`ASSUR [FLOOR: ...]`, `MUTAR [SCOPED — checked domains only]`, `POSEK BOUNDARY [Formal Floor: ...]`).
3. **Audit Boundary (TCB & Scope):** Explicit `checkedDomains`, `uncheckedDomains`, and `assumedMetzius` (empty evaluation scope is mathematically barred from emitting `MUTAR [SCOPED]` via `composeCompoundReceipt_empty_never_mutarScoped`).
4. **Receipt Taint Status & Structural `diffReceipts`:** Canonical RFC 8259 JSON (`schema_version: 1`) plus `diffReceipts` for *Nafkah Minah* exploration and CI regression gating.

### 2. Live Example — `lake exe AskPsak --preset egg-meorah-bgidin` (SA YD 87:5 vs. Shach & Taz)

```bash
lake exe AskPsak siman87 \
  --meat-kind poultry --meat-part egg_unlaid \
  --has-white true --has-hard-shell true --attached-to-gidin true \
  --milk cow --action eat_cold --ctx lchatchila \
  --map "unlaid egg still attached to sinews (מעורה בגידין)|UnlaidEggState.attachedToGidin=true|exact|Explicit SA YD 87:5 geder"
```

```markdown
## Teshuvah Receipt: YD 87:5 — Unlaid Egg Attached to Sinews (Me'orah B'Gidin) Eaten Cold with Cow Milk
_Schema v1 | Active Machlokos: Unlaid Egg Attached to Sinews (Me'orah B'Gidin, White+Yolk) [SA YD 87:5 vs. Shach (s.k. 10) & Taz (s.k. 6)]_

### 2. Verified Ruling & Proof Tree
#### Position: Shach (YD 87:5 s.k. 10), Taz/Maharshal (s.k. 6), Ashkenaz Poskim (...) — `ASSUR [FLOOR: D'Rabbanan]`
- Active Prohibitions: `Basar B'Chalav` — **D'Rabbanan** (`SHACH_TAZ.YD.87.5.meorah_bgidin`)

#### Position: Mechaber (SA YD 87:5), Rambam/Rif, Tosafos/Rosh (...) — `MUTAR [SCOPED — checked domains only]`
- Constructive Derivation: `[YD87.meat.of_unlaid_meorah_bgidin_mechaber]` (`SA.YD.87.5.meorah_bgidin_mechaber`)
```

### 3. Trace-Guided `DisputeTree` & *M'Mah Nafshach* Convergence
- Evaluators branch **only** on disputes consulted on that path ($O(2^k)$ in active disputes, independent of total library size).
- When two sides of a dispute converge to the same outcome via different proofs (e.g., chicken + raw whey under Mechaber vs. Rambam), `mergeDerivationLists` wraps them in a `Core.kuli_alma_convergence` (*M'Mah Nafshach*) node so no module proof is silently dropped and no one-sided *shita* leaks.

### 4. Exact Arithmetic & Safety Theorems
- **Pork-in-Milk Safety (`combineVerdicts_preserves_doraisa`):** Eating pork cooked in milk is `ASSUR [FLOOR: D'Oraisa — Lav]` (*Ma'achalos Asuros*, YD 79); cow blood in milk is `ASSUR [FLOOR: D'Oraisa — Kares]` (*Dam*, YD 66:1); pork-in-milk *hana'ah* is `MUTAR [SCOPED]` (YD 87:3).
- ***Chanan* Divergence Window (`chanan_divergence_window` & `chanan_mechaber_piece_joins_rest_of_pot`):** Exact `Nat` witnesses for SA & Rema YD 92:4, including Rema's *Hefsed Merubah* `PosekBoundary` and `stirring_saves_pot_from_chanan`.
- ***Nat bar Nat* & *Davar Charif* (`NatBarNat`):** Utensil flavor hops across YD 95–96 & 103 (*ben yomo*, *eino ben yomo*, tangible residue *be'ein*, *d'heteira* vs. *d'issura*, *charif*).

---

## Repository Structure

| Path | Role |
|---|---|
| `HalachaLib/Core.lean` | Normative lattice, `DoraisaRung`, `ProhibitionSeverity`, `IssurFinding`, `SourceAnchor`, `DerivationNode`, `DisputeTree`, `PsakReceipt`, `MetziusMapping`, Markdown/JSON renderers, `diffReceipts`, `SfekSfeikaWitness`, 60× *bitul* & *ma'amid*. |
| `HalachaLib/Ontology.lean` | Pure shared physical *cheftza* vocabulary (97 lines, zero strings). |
| `HalachaLib/Spec/` | **Tier 1 (Human-Auditable Law):** `BasicKashrus.lean`, `YorehDeah/Siman87.lean` (368 lines, 13 isolated `SeifNN` blocks with verbatim Hebrew SA & Rema), `YorehDeah/Taaruvos.lean`, `YorehDeah/NatBarNat.lean`. |
| `HalachaLib/Text/` | **Tier 2 (Display & Citation Cards):** `Ontology.lean` (87 lines), `YorehDeah/Siman87.lean` (242 lines). |
| `HalachaLib/Proofs/` | **Tier 3 (Kernel-Checked Proofs & Receipts):** Constructive `*Deriv` trees, soundness/trace-equivalence/safety theorems, and `PsakReceipt` builders. |
| `HalachaLib/YorehDeah/CompoundPsak.lean` | Multi-Siman `KitchenScenario` composer with dynamic domain tracking and `.contestedSafek` taint preservation. |
| `Cli/AskPsakLib.lean` & `Cli/AskPsak.lean` | Deterministic CLI (`--smoke`, `--preset`, `siman87`, `chanan`, `natbarnat`, `--map`, `--format md\|json`). |
| `Tests/GoldenTeshuvos.lean` & `Tests/AxiomAndShitaAudit.lean` | 14 compile-time golden *teshuvah* theorems + automatic full-environment `Lean.collectAxioms` gate covering `HalachaLib`, `Tests`, and `Cli`. |
| `docs/sources/YD_anchors.md` | Pinned primary-source catalog (94/94 `SourceAnchor.id`s and 10/10 `DisputeMeta.id`s synced verbatim). |
| `ci/audit_guards.sh` & `.github/workflows/ci.yml` | Static CI guardrails (banned constructs, `Spec/` import boundary, Rule A wildcard lint, per-`SeifNN` SHA-256 manifest, `jq` JSON schema validation). |
| `.agents/skills/` | Repeatable agent skills enforcing our architecture: `siman-authoring`, `halacha-boundary-audit`, and `text-drift-audit`. |

---

## Contributing & Agent Skills

Contributions from **both** *Talmidei Chachamim* and Lean 4 engineers are welcome — see [CONTRIBUTING.md](CONTRIBUTING.md) and our repository skills under `.agents/skills/`:
- **[`siman-authoring`](.agents/skills/siman-authoring/SKILL.md):** Recipe for authoring or upgrading a Siman in the 3-tier `Spec/` + `Text/` + `Proofs/` layout with verbatim Hebrew primary texts.
- **[`halacha-boundary-audit`](.agents/skills/halacha-boundary-audit/SKILL.md):** Blind adversarial 6-part *Kushyos* + Lean TCB audit protocol.
- **[`text-drift-audit`](.agents/skills/text-drift-audit/SKILL.md):** Fast Tier-2 audit verifying `.pretty`, `SourceAnchor`, and `DisputeMeta` text matches the Lean spec and `docs/sources/YD_anchors.md`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
