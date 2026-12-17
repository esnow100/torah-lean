# `torah-lean` — Formalizing Halacha & *Lomdus* in Lean 4

> **Can AI + Lean 4 do for Halacha and Talmudic *Lomdus* what AlphaProof and Mathlib are doing for mathematics — with Anneal-grade auditability and proof-carrying *Teshuvos*?**

`torah-lean` is an experimental, zero-Mathlib Lean 4 library formalizing **Shulchan Aruch & Rema (*Yoreh De'ah*)** with:
- **Small, human-auditable per-Se'if specifications** (`Spec/`) with verbatim Hebrew *Shulchan Aruch* & *Rema* directly above ~10–25 lines of pure Lean law,
- **Deterministic, zero-LLM proof-carrying *Teshuvos*** (`PsakReceipt` — Markdown + RFC 8259 Schema v1 JSON + structural *Nafkah Minah* diffs),
- **Trace-guided *machlokes* resolution** (`DisputeTree` — zero $O(2^N)$ blowup, *M'Mah Nafshach* convergence),
- **Explicit *Posek* judgment boundaries** (*Asei Lecha Rav*) and honest TCB scope declarations (`ASSUR [FLOOR: ...]`, `MUTAR [SCOPED]`, `POSEK BOUNDARY`), and
- **Compile-time full-environment verification** (`1,453 theorems`, `3,552 definitions`, `2,725,304` exhaustive assertions, `0 sorry`, `0 trustCompiler`, `0 custom axioms`, `-DwarningAsError=true`).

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

# 3. Run the axiom audit, canonical Posek profile filter, & exhaustive harness
lake exe AxiomAndShitaAudit
lake exe ExhaustiveHarness

# 4. Run the deterministic Psak CLI (12 presets + structured queries in Markdown or JSON)
lake exe AskPsak --smoke
lake exe AskPsak --preset egg-meorah-bgidin --format md
lake exe AskPsak --preset siman89-hard-cheese --format md
lake exe AskPsak --preset egg-meorah-bgidin --format json | jq .
```

Expected verification banner:
```text
AXIOM AUDIT PASSED: 1453 kernel theorem declarations and 3552 definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms).
EXHAUSTIVE HARNESS PASSED: 2725304 assertions verified clean.
ALL AUDIT GUARDS PASSED.
ASKPSAK SMOKE PASSED: 12/12 presets rendered valid Markdown and JSON.
```

---

## 3-Tier Audit Architecture + Pluggable 4th-Tier `Lomdus/` (Inspired by Anneal)

Every Siman cleanly separates **Halachic Law**, **Human Text / Citations**, **Machine Proofs**, and optional **Competing Conceptual *Lomdus* Models** so each tier has a tiny, dedicated audit surface:

| Tier | Files | What Lives Here | Who Audits It |
|---|---|---|---|
| **1. Pure Law (`Spec/` + `Ontology.lean`)** | `HalachaLib/Ontology.lean`, `HalachaLib/Spec/YorehDeah/Siman{66,79,81,87,88,89,92,95,96,98,99,100,101,103}.lean` | Shared species-typed physical vocabulary (`Ontology.lean`), Siman-local halachic classifications, verbatim Hebrew SA & Rema directly above every Rule 0 per-se'if function inside isolated `namespace SeifNN` blocks. **Zero prose strings, zero citation cards, zero proofs.** | ***Talmid Chacham*** — *"Does this 15-line Lean function match the Hebrew Shulchan Aruch right above it?"* |
| **2. Text & Citations (`Text/`)** | `HalachaLib/Text/Ontology.lean`, `HalachaLib/Text/YorehDeah/Siman*.lean` | `.pretty` formatters, `DisputeMeta` display labels, `SourceAnchor` citation cards (synced with `docs/sources/YD_anchors.md`), and TCB scope lists. | **LLM / Engineer** — *"Do these English labels and citations match the Lean constructors and primary-source catalog?"* |
| **3. Proofs & Receipts (`Proofs/` + `Pipelines/`)** | `HalachaLib/Proofs/YorehDeah/Siman*.lean`, `HalachaLib/Pipelines/{BaselineKashrus,PotBitul,UtensilTransfer,CompoundPsak}.lean` | Constructive `Type`-valued derivations (`*Deriv`), soundness & trace-equivalence theorems, safety/monotonicity/tier-ceiling invariants, and single- & multi-Siman `PsakReceipt` builders. | **Lean 4 Kernel ONLY** — as long as `AxiomAndShitaAudit` reports `0 sorry` and `0 custom axioms`, nobody needs to manually audit tactic proofs. |
| **4. Conceptual *Lomdus* (`Lomdus/`)** | `HalachaLib/Lomdus/Siman89WaitingModels.lean` | Pluggable *ta'amei ha'din* / *chakirah* models over shared physical *metzius* (e.g., pure Rashi *moshach ta'am* vs. pure Rambam *bein ha'shinayim* vs. normative SA/Rema synthesis) with kernel-verified *Nafkah Minah* comparison theorems. | ***Talmid Chacham* / Researcher** — compare competing conceptual theories side by side. |

```mermaid
flowchart TD
    Core["Core.lean<br/>(Normative Lattice, DoraisaRung, DisputeTree,<br/>PsakReceipt, HalachicProfile, diffReceipts)"]
    Ont["Ontology.lean<br/>(Species-typed MeatPortion, Mammal-only Milk,<br/>ShechitaStatus, Utensil/Stirring/CookedPot)"]
    Spec["Spec/YorehDeah/SimanNN.lean (Tier 1 — Talmid Chacham Audit)<br/>Verbatim Hebrew SA/Rema + 1 se'if = 1 function<br/>(Siman 66, 79, 81, 87, 88, 89, 92, 95, 96, 98–101, 103)"]
    Text["Text/YorehDeah/SimanNN.lean (Tier 2 — Text-Drift Audit)<br/>SourceAnchor cards, DisputeMeta labels, .pretty<br/>(synced with docs/sources/YD_anchors.md)"]
    Proofs["Proofs/YorehDeah/SimanNN.lean (Tier 3 — Lean Kernel Only)<br/>Constructive Type-valued derivations,<br/>Soundness theorems, PsakReceipt builders"]
    Lomdus["Lomdus/ (Tier 4 — Pluggable Conceptual Models)<br/>Rashi vs. Rambam Siman 89 Nafkah Minah Comparisons"]
    Pipe["Pipelines/ & Cli/AskPsak<br/>(BaselineKashrus, PotBitul, UtensilTransfer, CompoundPsak,<br/>siman87 / siman88 / siman89 / siman92 / siman95 CLI)"]
    Audit["AxiomAndShitaAudit + GoldenTeshuvos + ExhaustiveHarness + ci/audit_guards.sh<br/>(0 sorry, 0 custom axioms, 2.7M+ assertions, Rule A lint)"]

    Core --> Spec
    Ont --> Spec
    Spec --> Text
    Text --> Proofs
    Spec --> Proofs
    Proofs --> Pipe
    Proofs --> Lomdus
    Pipe --> Audit
    Lomdus --> Audit
```

### `Ontology.lean` vs. Siman-Local Types
- **`HalachaLib/Ontology.lean`** describes **what is physically on the kitchen counter** (shared across many *simanim* — e.g., `MeatPortion`, `UnlaidEggState`, `MilkSubstance`, `CookingMethod`, `MixtureAction`, `FlavorKind`, `Utensil`, `PotIngredient`, `CookedPot`).
- **Siman-local types** inside `Spec/YorehDeah/SimanXX.lean` (e.g., `MeatBasarClass` and `MilkTier` in `Spec/YorehDeah/Siman87.lean`, `TableHeker` in `Spec/YorehDeah/Siman88.lean`) describe **how that specific Siman classifies the object** (e.g., pork and cow blood are both `.excluded` under Siman 87 *Basar B'Chalav*, while Siman 79 and Siman 66 classify them as `D'Oraisa — Lav` and `D'Oraisa — Kares` respectively).

---

## Key Capabilities

### 1. Proof-Carrying 4-Part `PsakReceipt` (Zero LLM)
Every receipt emitted by `evalSiman87Receipt`, `evalSiman88Receipt`, `evalChananReceipt`, `evalPotBitulReceipt`, `evalNatBarNatReceipt`, and `evalCompoundKitchenReceipt` is constructed directly from kernel-checked `Type`-valued derivations (eliminating citation drift by construction) and contains:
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
- When two sides of a dispute converge to the same outcome via different proofs (e.g., chicken + raw whey under Mechaber vs. Rambam, or strict non-siblings with separate tablecloths under SA vs. Maharshal), `mergeDerivationLists` wraps them in a `Core.kuli_alma_convergence` (*M'Mah Nafshach*) node so no module proof is silently dropped and no one-sided *shita* leaks.

### 4. Exact Arithmetic & Safety Theorems
- **Pork-in-Milk Safety (`combineVerdicts_preserves_doraisa`):** Eating pork cooked in milk is `ASSUR [FLOOR: D'Oraisa — Lav]` (*Ma'achalos Asuros*, YD 79); cow blood in milk is `ASSUR [FLOOR: D'Oraisa — Kares]` (*Dam*, YD 66:1); pork-in-milk *hana'ah* is `MUTAR [SCOPED]` (YD 87:3).
- ***Table Heker* (`Siman88`):** Eating vs. prep/staging table, single diner, strangers vs. acquainted diners, *SA/Shach/Taz vs. Maharshal* (`makpidin`), *Rema/Shach vs. Bach* (unusual drinking vessel), and *L'Kuli Alma* shared cup/bread/salt override.
- ***Chanan* Divergence Window (`Siman92`):** Exact `Nat` witnesses for SA & Rema YD 92:4, including Rema's *Hefsed Merubah* `PosekBoundary` and `stirring_saves_pot_from_chanan`.
- ***Nat bar Nat*, *Davar Charif* & *Eino Ben Yomo* (`Siman95`, `Siman96`, `Siman103` → `Pipelines/UtensilTransfer`):** Utensil flavor hops across YD 95–96 & 103 (*ben yomo*, *eino ben yomo*, tangible residue *be'ein*, *d'heteira* vs. *d'issura*, *charif*).

---

## Repository Structure

| Path | Role |
|---|---|
| `HalachaLib/Core.lean` | Normative lattice, `DoraisaRung`, `ProhibitionSeverity`, `IssurFinding`, `SourceAnchor`, `DerivationNode`, `DisputeTree`, `PsakReceipt`, `MetziusMapping`, Markdown/JSON renderers, `diffReceipts`, `SfekSfeikaWitness`, 60× *bitul* & *ma'amid*. |
| `HalachaLib/Ontology.lean` | Pure shared physical *cheftza* vocabulary (animals/milk, utensils/flavors, cooked pots; zero strings). |
| `HalachaLib/Spec/YorehDeah/` | **Tier 1 (Human-Auditable Law — 1 File per Siman):** `Siman66`, `Siman79`, `Siman81`, `Siman87`, `Siman88`, `Siman92`, `Siman95`, `Siman96`, `Siman98`, `Siman99`, `Siman100`, `Siman101`, `Siman103` — each with verbatim Hebrew SA & Rema above isolated `SeifNN` blocks. |
| `HalachaLib/Text/` | **Tier 2 (Display & Citation Cards):** `Ontology.lean` + 1-to-1 `Text/YorehDeah/SimanNN.lean` files. |
| `HalachaLib/Proofs/YorehDeah/` | **Tier 3 (Kernel-Checked Proofs & Receipts):** 1-to-1 `Proofs/YorehDeah/SimanNN.lean` constructive `*Deriv` trees & soundness theorems. |
| `HalachaLib/Pipelines/` | Thin cross-Siman orchestrators (`BaselineKashrus`, `PotBitul`, `UtensilTransfer`, `CompoundPsak`) composing individual Siman modules without defining new halachic law. |
| `Cli/AskPsakLib.lean` & `Cli/AskPsak.lean` | Deterministic CLI (`--smoke`, `--preset`, `siman87`, `siman88`, `siman92`, `siman95`, `--map`, `--format md\|json`). |
| `Tests/GoldenTeshuvos.lean` & `Tests/AxiomAndShitaAudit.lean` | 16 compile-time golden *teshuvah* theorems (`G1`–`G16`) + automatic full-environment `Lean.collectAxioms` gate covering `HalachaLib`, `Tests`, and `Cli`. |
| `docs/sources/YD_anchors.md` | Pinned primary-source catalog (109/109 `SourceAnchor.id`s and 12/12 `DisputeMeta.id`s synced verbatim). |
| `ci/audit_guards.sh` & `.github/workflows/ci.yml` | Static CI guardrails (banned constructs, `Spec/` ↛ `Text/`/`Proofs/`/`Pipelines/` import boundary, Rule A wildcard lint, per-`SeifNN` SHA-256 manifest, `jq` JSON schema validation). |
| `.agents/skills/` | Repeatable agent skills enforcing our architecture: `siman-authoring`, `halacha-boundary-audit`, and `text-drift-audit`. |

---

## Contributing & Agent Skills

Contributions from **both** *Talmidei Chachamim* and Lean 4 engineers are welcome — see [CONTRIBUTING.md](CONTRIBUTING.md) and our repository skills under `.agents/skills/`:
- **[`siman-authoring`](.agents/skills/siman-authoring/SKILL.md):** Recipe for authoring or upgrading a Siman in the 3-tier `Spec/` + `Text/` + `Proofs/` layout with verbatim Hebrew primary texts.
- **[`halacha-boundary-audit`](.agents/skills/halacha-boundary-audit/SKILL.md):** Blind adversarial 6-part *Kushyos* + Lean TCB audit protocol.
- **[`text-drift-audit`](.agents/skills/text-drift-audit/SKILL.md):** Fast Tier-2 audit verifying `.pretty`, `SourceAnchor`, and `DisputeMeta` text matches the Lean spec and `docs/sources/YD_anchors.md`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
