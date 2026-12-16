# `torah-lean` — Formalizing Halacha & *Lomdus* in Lean 4

> **Can AI + Lean 4 do for Halacha and Talmudic *Lomdus* what AlphaProof and Mathlib are doing for mathematics?**

`torah-lean` is an experimental, zero-Mathlib Lean 4 library formalizing **Shulchan Aruch & Rema (*Yoreh De'ah*)** with **1-se'if-per-function primary-source alignment** (verbatim Hebrew *Shulchan Aruch* & *Rema* text directly above every se'if function), machine-checked proofs, exact se'if-level assumption receipts, automatic *machlokes* (dispute) detection, canonical *Posek* profile tagging, and explicit *Posek* judgment boundaries (*Asei Lecha Rav*).

> [!IMPORTANT]
> **Halachic Disclaimer:** This is a formal-methods and Torah-research project, **NOT** a tool for practical *psak* (*Halacha L'Ma'aseh*). Real-world halachic questions involve physical *metzius*, *minhag hamakom*, *hefsed merubah*, and rabbinic judgment that cannot be delegated to software. Always consult a qualified *Rav* / *Posek*.

---

## Why Lean 4 for Halacha?

LLMs answering halachic questions routinely hallucinate citations, conflate *shitot* (opinions), or drop critical edge conditions. Lean 4 gives us three capabilities in one language:

1. **Executable Scenario Evaluation:** Feed in a concrete kitchen scenario and get a deterministic ruling with exact se'if citations, active *machlokos*, and canonical *Posek* profiles.
2. **Kernel-Checked Proofs & *Lomdus*:** **137 hand-written theorems** (364 kernel-checked theorem declarations including Lean-generated lemmas) prove universal invariants across *all* mixtures, volumes, and *Poskim*—enforcing at compile time **0 `sorry`**, **0 `trustCompiler`**, and **0 custom axioms** (`Lean.collectAxioms`).
3. **Exhaustive Combinatorial & Primary-Source Testing:** `ExhaustiveHarness` sweeps 20,016+ input combinations (334,543 assertions) verifying zero empty citations, zero wording mismatches, exact `DisputeTree` ↔ typeclass equivalence across all 32 Siman 87 configurations, and primary-source golden regressions.

---

## Quickstart (Clean Build in ~25–60 Seconds, Zero Mathlib)

Requires [Lean 4 via `elan`](https://github.com/leanprover/elan) (`lean-toolchain` is pinned to `leanprover/lean4:v4.36.0`).

```bash
lake build
lake exe AxiomAndShitaAudit
lake exe ExhaustiveHarness
```

Expected verification output:
```text
AXIOM AUDIT PASSED: 364 kernel theorem declarations (hand-written + Lean-generated) and 926 definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms).
EXHAUSTIVE HARNESS PASSED: 334543 assertions verified clean across:
  - Siman 87 + BasicKashrus: 14592 scenarios (0 empty citations, 0 wording bugs, 32-shita tree equivalence)
  - Rennet (YD 87:10-11):    288 scenarios (vol=0 always MUTAR, Rema 87:10 citation)
  - Ta'aruvos & Chanan:      1296 scenarios (YD 92:1-4, 98:1/9, 99:5, 100:1, 101:1)
  - Nat bar Nat & Charif:    3840 scenarios (YD 95:1-2, 96:1, 103:5-6 + 60x boundaries)
  - All 14 primary-source audit regressions verified!
```

---

## Architecture Highlights

```mermaid
flowchart TD
    O["Ontology.lean<br/>(Species-typed MeatPortion & Mammal-only Milk,<br/>biologically illegal states unrepresentable)"] --> BK["BasicKashrus.lean<br/>(1 se'if = 1 fn: YD 66:1, 66:9–10,<br/>79:1, 81:1, 81:7)"]
    O --> S87["Siman87.lean<br/>(1 se'if = 1 fn: YD 87:1–11,<br/>Soundness & Completeness)"]
    O --> T["Taaruvos.lean<br/>(1 se'if = 1 fn: YD 92:1–4,<br/>98:1 & 9, 99:5, 100:1, 101:1)"]
    O --> N["NatBarNat.lean<br/>(1 se'if = 1 fn: YD 95:1–2,<br/>96:1, 103:5–6 + 60x limits)"]
    BK --> C["Core.lean<br/>(Ruling Lattice, ScopedVerdict,<br/>DisputeTree Monad, HalachicProfile)"]
    S87 --> C
    T --> C
    N --> C
    C --> A["AxiomAndShitaAudit.lean<br/>(Compile-time collectAxioms + CLI)"]
    C --> E["ExhaustiveHarness.lean<br/>(334,543 combinatorial & golden checks)"]
```

### 1. Primary-Source Modeling Discipline (1 Se'if = 1 Lean Function)
Every halachic rule in `HalachaLib` is decomposed **1 se'if = 1 Lean function** (`seif_66_10_humanBlood`, `seif_87_3_almondMilkMarisAyin`, `seif_92_4_chananApplies`, `seif_98_1_and_9_bitulPerIssur`, `seif_103_5_einoBenYomo`, etc.) with the **verbatim Hebrew *Shulchan Aruch* & *Rema* text** quoted directly in the docstring above the function so reviewers can audit every branch line-for-line against the primary text.

### 2. Multi-*Issur* Composition & Guaranteed Non-Empty Citations
In YD 87:3, pork is exempt from *Basar B'Chalav* (so it is permitted in *hana'ah*). A naive single-chapter formalization accidentally rules *"eating pork cooked in milk is `MUTAR`."*

In `torah-lean`, every module returns a **`ScopedVerdict`** (`.notApplicable`, `.applies`, or `.needsPosek`)—never global permissibility. `combineVerdicts` and `combineVerdictTrees` merge all active *issur* modules via a monotonic ruling lattice, backed by universal safety and receipt-preservation theorems:

```lean
theorem combineVerdicts_preserves_doraisa
    (vs : List ScopedVerdict) (issur : IssurId) (c : Citation)
    (h_mem : ScopedVerdict.applies issur .doraisa c ∈ vs) :
    (combineVerdicts vs).ruling = .assur .doraisa

theorem combineVerdictTrees_nonempty_receipts
    (vts : List (DisputeTree ScopedVerdict)) (h_ne : vts ≠ []) ... :
    pos.result.receipts ≠ []
```

### 3. Exact Arithmetic for *Bitul b'Shishim* (SA 98:9) & *Chanan* (YD 92:2–4)
- **Distinct *Issurim* Join *Heter* (SA YD 98:9):** `Taaruvos.lean` proves (`sa_98_9_distinct_issurim_join_heter`) that distinct prohibitions (e.g., 1mL blood + 1mL *cheilev* in 59mL soup) join the permitted volume (`59 + 1 = 60 ≥ 60 * 1` → `MUTAR`), and proves (`sa_98_9_batel_doraisa_does_not_upgrade_derabanan`) that a nullified *D'Oraisa* item never upgrades a *D'Rabbanan* failure to *D'Oraisa*.
- **Exact *Chanan* Window (SA & Rema YD 92:2 & 92:4):** Models all 3 stirring states (`stirredOrCoveredInitially`, `stirredLaterOnly`, `neverStirredOrCovered`), Rema 92:4's *davuk / out-of-gravy* requirement, and Mechaber 92:4's *"אפילו חתיכה עצמה חוזרת להיות מותרת"*, proving the exact divergence window (`chanan_divergence_window`):

$$60d \le V < 60(p + d)$$

### 4. Trace-Guided Dispute Resolution (`DisputeTree`) & Canonical *Posek* Profiles
Evaluators run in the lazy **`DisputeTree`** monad (`HalachaLib/Core.lean`), branching on a `DisputeMeta` only when control flow consults it, pruning duplicate path queries, and collapsing insensitive branches bottom-up with stepwise *D'Oraisa* short-circuiting:
- **0 active disputes (*L'Kuli Alma*):** returns 1 unconditional position (`branchCount = 0`), backed by universal outcome theorems (`DisputeTree.toResolution_kuliAlma_universal_outcome`).
- **1+ active disputes:** emits minimal path-sensitive positions AND maps each position against `HalachicProfile` (`Mechaber / Sefard`, `Rema / Ashkenaz`, `Shach / Ashkenaz`, `Rambam / Rif`), explicitly tagging synthetic cross-shita combinations that no standard *Posek* holds simultaneously (e.g., Mechaber on YD 92:4 + Rema on YD 95:2).

### 5. First-Class *She'eilas Chacham* (`PosekBoundary`) & Soundness/Completeness
- Open-textured judgment calls (such as *Hefsed Merubah* in YD 92:4, or uncertain permitted-coagulant sufficiency in *Zeh V'Zeh Gorem*, Shach vs. Taz YD 87:11) surface as typed `PosekBoundary` values that fail safe (*l'chumra*).
- `Siman87.lean` defines Siman 87:1–9 as an inductive inference system `BasarBeChalavProhibits : ... → NormTier → Prop` and proves exact soundness & completeness (`evalBasarBeChalav_iff_prohibits`).

---

## Repository Structure

| File | Scope |
|---|---|
| `HalachaLib/Core.lean` | Normative lattice, `ScopedVerdict`, `PsakResult`, `PosekBoundary`, `DisputeTree`, `HalachicResolution`, `HalachicProfile`, generic `SfekSfeikaWitness` + 2×2 *Rov* model, exact `Nat` 60× *bitul* & *ma'amid*. |
| `HalachaLib/Ontology.lean` | Species-typed `MeatPortion` (`MammalPart`, `PoultryPart`, `SimpleAnimalPart`, `HumanPart`), mammal-only `MilkSubstance`, and method-typed `MixtureAction` (biologically impossible states unrepresentable at compile time). |
| `HalachaLib/Issurim/BasicKashrus.lean` | Per-se'if baseline *Dam* (YD 66:1, 66:9, 66:10 incl. Rema *אינו אוסר תערובתו*) and *Ma'achalos Asuros* (YD 79:1 incl. Tosafos/Rosh, 81:1, 81:7). |
| `HalachaLib/YorehDeah/Siman87.lean` | Per-se'if YD 87:1–11 (Mechaber, Rema, Shach), 5 atomic *machlokes* typeclasses, inductive `BasarBeChalavProhibits` soundness/completeness, exact-volume rennet (`rennetVol = 0` safe) & *Zeh V'Zeh Gorem*. |
| `HalachaLib/YorehDeah/Taaruvos.lean` | Per-se'if multi-ingredient `CookedPot` (YD 98:1 & 98:9, 99:5 `PotQueryKind`, 100:1 zero-volume *Beryah*, 101:1 *Davar Chashuv*) and 3-state *Chanan* (YD 92:1–4, hit piece + rest of pot). |
| `HalachaLib/YorehDeah/NatBarNat.lean` | Per-se'if multi-hop utensil flavor transfer (YD 95:1–2, 96:1, 103:5–6) with `UtensilQuery` (already-cooked vs. cooking *l'chatchila*) and exact 60× `UtensilCookingVols` limits. |
| `Tests/AxiomAndShitaAudit.lean` | Automatic full-environment `Lean.collectAxioms` gate + canonical *Posek* profiles + executable multi-Siman CLI. |
| `Tests/ExhaustiveHarness.lean` | Automated 334,543-assertion combinatorial sweep & primary-source golden regression suite run in CI. |
| `CONTRIBUTING.md` | Lean 4 & Halachic quality guardrails (1 se'if = 1 function with verbatim Hebrew text, exhaustive matching, monotonicity/tier-ceiling invariants, primary-source checklist). |

---

## Roadmap

- **Compound Kitchen Pipeline:** Chain `NatBarNat` → `Taaruvos` → `Siman87` into multi-step utensil-and-pot cascades where 3+ *machlokos* interact simultaneously.
- **Formal *Lomdus* / *Sfek Sfeika* Engine (Shach YD 110):** Model *Chazakah*, *Rov*, *Mithapech*, and competing *chakiros* (*Shach* vs. *R' Shimon Shkop*) to verify and discover *nafkah minahs*.
- **Temporal Halacha (YD Siman 89):** Event-timeline state machine for waiting between meat and dairy (*kinuach v'hadachah*, *tavshil shel basar*, aged cheese, 1/3/6-hour *minhagim*).
- **Golden *Teshuvos* Benchmark:** Expand `ExhaustiveHarness` against classic *she'eilos* from *Nosei Keilim* and modern *Poskim* to continuously audit halachic fidelity.

---

## Contributing

Contributions from **both** worlds are deeply welcome—see [CONTRIBUTING.md](CONTRIBUTING.md) for our Lean 4 and halachic fidelity guardrails:
- ***Talmidei Chachamim* & Halacha Reviewers:** Open an issue whenever a modeled rule misses a nuance in *Shulchan Aruch*, *Rema*, *Shach*, *Taz*, or *Pri Megadim*—or suggest classic *she'eilos* for our golden test suite.
- **Lean 4 / Formal-Methods Engineers:** Help extend the declarative proof systems, sharpen automation/tactics, or build new *Simanim* and *Lomdus* modules. Every PR is automatically checked by CI with `-DwarningAsError=true`, `Lean.collectAxioms` (`0 sorry`, `0 trustCompiler`, `0 custom axioms`), and `lake exe ExhaustiveHarness`.

## License

Apache-2.0 — see [LICENSE](LICENSE).
