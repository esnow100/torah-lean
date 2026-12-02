# `torah-lean` — Formalizing Halacha & *Lomdus* in Lean 4

> **Can AI + Lean 4 do for Halacha and Talmudic *Lomdus* what AlphaProof and Mathlib are doing for mathematics?**

`torah-lean` is an experimental, zero-Mathlib Lean 4 library formalizing **Shulchan Aruch & Rema (*Yoreh De'ah*)** with machine-checked proofs, exact se'if-level assumption receipts, automatic *machlokes* (dispute) detection, and explicit *Posek* judgment boundaries (*Asei Lecha Rav*).

> [!IMPORTANT]
> **Halachic Disclaimer:** This is a formal-methods and Torah-research project, **NOT** a tool for practical *psak* (*Halacha L'Ma'aseh*). Real-world halachic questions involve physical *metzius*, *minhag hamakom*, *hefsed merubah*, and rabbinic judgment that cannot be delegated to software. Always consult a qualified *Rav* / *Posek*.

---

## Why Lean 4 for Halacha?

LLMs answering halachic questions routinely hallucinate citations, conflate *shitot* (opinions), or drop critical edge conditions. Lean 4 gives us two capabilities in one language:

1. **Executable Scenario Evaluation:** Feed in a concrete kitchen scenario and get a deterministic ruling with exact se'if citations and active *machlokos*.
2. **Kernel-Checked Proofs & *Lomdus*:** Prove universal invariants across *all* mixtures, volumes, and *Poskim*—and enforce at compile time that every theorem has **0 `sorry`**, **0 `trustCompiler`**, and **0 custom axioms** (`Lean.collectAxioms`).

---

## Quickstart (Builds in ~5 Seconds, Zero Mathlib)

Requires [Lean 4 via `elan`](https://github.com/leanprover/elan) (`lean-toolchain` is pinned to `leanprover/lean4:v4.36.0`).

```bash
lake build
lake exe AxiomAndShitaAudit
```

Expected output starts with:
```text
AXIOM AUDIT PASSED: 305 theorems and 779 definitions verified clean (0 sorry, 0 trustCompiler, 0 custom axioms).
```

---

## Architecture Highlights

```mermaid
flowchart TD
    O["Ontology.lean<br/>(Orthogonal AnimalKind x AnimalPart,<br/>unrepresentable illegal states)"] --> BK["BasicKashrus.lean<br/>(Ma'achalos Asuros YD 79/81,<br/>Dam YD 66)"]
    O --> S87["Siman87.lean<br/>(Basar B'Chalav 87:1–11,<br/>Soundness & Completeness)"]
    O --> T["Taaruvos.lean<br/>(Multi-ingredient Pots YD 98–101,<br/>Cascading Chanan YD 92)"]
    O --> N["NatBarNat.lean<br/>(Utensil Flavor Hops YD 95–96, 103)"]
    BK --> C["Core.lean<br/>(Ruling Lattice, ScopedVerdict,<br/>DisputeTree Monad, HalachicResolution)"]
    S87 --> C
    T --> C
    N --> C
    C --> A["AxiomAndShitaAudit.lean<br/>(Compile-time collectAxioms + CLI)"]
```

### 1. Multi-*Issur* Composition ("The Pork-in-Milk Safety Guarantee")
In YD 87:3, pork is exempt from *Basar B'Chalav* (so it is permitted in *hana'ah*). A naive single-chapter formalization accidentally rules *"eating pork cooked in milk is `MUTAR`."*

In `torah-lean`, every module returns a **`ScopedVerdict`** (`.notApplicable`, `.applies`, or `.needsPosek`)—never global permissibility. `combineVerdicts` merges all active *issur* modules via a monotonic ruling lattice, backed by a universal safety theorem:

```lean
theorem combineVerdicts_preserves_doraisa
    (vs : List ScopedVerdict) (issur : IssurId) (c : Citation)
    (h_mem : ScopedVerdict.applies issur .doraisa c ∈ vs) :
    (combineVerdicts vs).ruling = .assur .doraisa
```

As a corollary, eating pork cooked in milk is proved `ASSUR (D'Oraisa)` (from *Ma'achalos Asuros*, YD 79) across every *shita*, while deriving *hana'ah* from it is `MUTAR` (YD 87:3).

### 2. Exact Arithmetic Window for a 500-Year-Old *Machlokes* (*Chanan*, YD 92:4)
When a forbidden drop of volume `d` lands on an unstirred piece of volume `p` inside a pot of remaining volume `V`:
- **Mechaber (YD 92:4):** *Chatichah Na'asis Neveilah (Chanan)* applies only to *Basar B'Chalav*, so for *She'ar Issurim* you only need `60 * d`.
- **Rema (YD 92:4):** *Chanan* applies to all *issurim*, amplifying the forbidden volume from `d` to `p + d`!

`Taaruvos.lean` proves the exact closed-form divergence window (`chanan_divergence_window`):

$$60d \le V < 60(p + d)$$

inside which **Mechaber** rules `MUTAR` and **Rema** rules `ASSUR (D'Rabbanan)` (*Chanan b'She'ar Issurim*, Shach YD 92:4)—and proves (`stirring_saves_pot_from_chanan`) that stirring or covering the pot (`gi'es` / `kis'ah`) collapses the entire dispute back to `MUTAR` *L'Kuli Alma* whenever `p + V ≥ 60 * d`.

### 3. Trace-Guided Dispute Resolution (`DisputeTree`, No $2^N$ Config Blowup)
Polling every *Posek* in history—or enumerating all $2^N$ combinations of every *machlokes* in the library—doesn't scale. Instead, evaluators run in the lazy **`DisputeTree`** monad (`HalachaLib/Core.lean`), which only branches on a `DisputeMeta` when control flow actually consults it, prunes duplicate path queries, and collapses insensitive branches bottom-up (with stepwise lattice short-circuiting in `combineVerdictTrees`):
- **0 active disputes (*L'Kuli Alma*):** returns 1 unconditional position (`assumptions = []`) with `branchCount = 0` on settled paths, backed by universal theorems (`DisputeTree.toResolution_kuliAlma_universal_outcome`, `evalResolution_kuliAlma_universal`) guaranteeing identical `ruling` and `posekBoundaries` across **every** possible valuation without enumerating $2^N$ configs.
- **1+ active disputes:** emits minimal, path-sensitive positions naming *only* the dispute(s) that actually alter the outcome (`ruling` or `posekBoundaries`)—capturing both `MUTAR` vs. `ASSUR` splits (e.g., 87:6 *chalav zachar*, 92:4 *Chanan*, 95:2 *Nat bar Nat*) and `D'Oraisa` vs. `D'Rabbanan` tier splits (e.g., 87:8 *nesiuvai* raw whey), while short-circuiting redundant downstream branches.

### 4. First-Class *She'eilas Chacham* (`PosekBoundary`)
Inspired by H.L.A. Hart's open texture and `LegalLean`'s `FormalisationBoundary`, open-textured halachic judgment calls (such as *Hefsed Merubah* in YD 92:4, or uncertain permitted-coagulant sufficiency in *Zeh V'Zeh Gorem*, Shach vs. Taz YD 87:11) are represented as typed `PosekBoundary` objects that fail safe (*l'chumra*) while explicitly flagging where a human *Posek* must weigh in.

### 5. Declarative Inductive Proofs + Soundness & Completeness (`Siman87.lean`)
Rather than relying on `rfl` unit tests over lookup tables, `Siman87.lean` defines Siman 87:1–9 as an inductive inference system `BasarBeChalavProhibits : ... → NormTier → Prop` and proves exact equivalence (`evalBasarBeChalav_iff_prohibits`):

```lean
theorem evalBasarBeChalav_iff_prohibits ... :
    evalBasarBeChalavRuling mix act = .assur t ↔ BasarBeChalavProhibits mix act t
```

---

## Sample CLI Output (`lake exe AxiomAndShitaAudit`)

```text
=== S1. Pork cooked in kosher cow milk — EATING (YD 79 + 87:3 safety guarantee) ===
  Active Disputes: None (L'Kuli Alma)
  * [Unconditional — L'Kuli Alma] -> ASSUR (D'Oraisa)
      - Vayikra 11 / SA YD 79: Flesh/parts of a non-kosher animal are Assur D'Oraisa to eat
      - SA YD 81: Milk from kosher species has no baseline Ma'achalos Asuros prohibition
      - SA YD 87:3: Non-kosher animal (behemah temeah) is excluded from Basar B'Chalav (Ma'achalos Asuros evaluated separately)

=== A1. Non-kosher fat drop (2mL) on 50mL piece in 1000mL unstirred pot (YD 92:4) ===
  Active Disputes: Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim [SA & Rema YD 92:4]
  * [Rema (YD 92:4), Tosafos/Rosh, Ashkenaz practice (...)] -> ASSUR (D'Rabbanan)
      - Rema & Shach YD 92:4: Chanan b'She'ar Issurim (D'Rabbanan): rest of pot (1000) >= 60 * drop (2) but < 60 * Chanan volume (52)
  * [Mechaber (SA 92:4), Rambam/Rashba, Sefard practice (...)] -> MUTAR
      - SA YD 92:4 (Mechaber): Rest of pot (1000) >= 60 * effective forbidden volume (2) -> rest of pot is permitted

=== A2. Same drop, but pot was stirred/covered (YD 92:1–2) ===
  Active Disputes: None (L'Kuli Alma)
  * [Unconditional — L'Kuli Alma] -> MUTAR
      - SA YD 92:1–2: Pot was stirred/covered (gi'es/kis'ah): whole pot (1050) >= 60 * drop (2) -> permitted

=== A3. Same unstirred drop with Hefsed Merubah (YD 92:4 Posek Boundary) ===
  Active Disputes: Chatichah Na'asis Neveilah (Chanan) on She'ar Issurim [SA & Rema YD 92:4]
  * [Rema (YD 92:4), ...] -> ASSUR (D'Rabbanan)
      [POSEK BOUNDARY] (Rema & Shach YD 92:4): Rema YD 92:4 applies Chanan to She'ar Issurim (D'Rabbanan per Shach), forbidding the pot;
      however, 60x exists against the original drop and Hefsed Merubah is present — consult a Posek whether to rely on Mechaber/lenient views.
  * [Mechaber (SA 92:4), ...] -> MUTAR

=== A5. Pareve pasta in clean Ben Yomo dairy pot, eaten with meat L'Chatchila (YD 95:2) ===
  Active Disputes: Nat bar Nat d'Heteira L'Chatchila (Clean Ben Yomo Pot) [SA & Rema YD 95:1–2]
  * [Mechaber (SA 95:1–2), ...] -> MUTAR
  * [Rema (YD 95:2), ...] -> ASSUR (D'Rabbanan)

=== A6. Onions (Charif) in clean Ben Yomo dairy pot, eaten cold with meat B'Dieved (YD 95:2 / 96:4) ===
  Active Disputes: None (L'Kuli Alma)
  * [Unconditional — L'Kuli Alma] -> ASSUR (D'Rabbanan)
      - Rema YD 95:2 / YD 96:4: Davar Charif cooked in a Ben Yomo pot acquires full meat/dairy status (no Nat bar Nat leniency); eating with opposite food -> Assur D'Rabbanan
```

---

## Repository Structure

| File | Scope |
|---|---|
| `HalachaLib/Core.lean` | Normative lattice, `ScopedVerdict`, `PsakResult`, `PosekBoundary`, `HalachicResolution`, generic `SfekSfeikaWitness` + 2×2 *Rov* model, exact `Nat` 60× *bitul* & *ma'amid*. |
| `HalachaLib/Ontology.lean` | Orthogonal `AnimalKind` × `AnimalPart`, `MilkSubstance`, and `MixtureAction` (illegal states unrepresentable). |
| `HalachaLib/Issurim/BasicKashrus.lean` | Exhaustive baseline *Ma'achalos Asuros* (YD 79/81), *Dam* (YD 66:1, 66:10), and YD 66:9 fish blood sharing `applyMarisAyin`. |
| `HalachaLib/YorehDeah/Siman87.lean` | Complete YD 87:1–11 (Mechaber + Rema), 4 atomic *machlokes* typeclasses, inductive `BasarBeChalavProhibits` soundness/completeness, exact-volume rennet & *Zeh V'Zeh Gorem*. |
| `HalachaLib/YorehDeah/Taaruvos.lean` | Multi-ingredient `CookedPot`, *Beryah* / *Davar Chashuv* / *Ma'amid* / *Ein Mevatlin* (YD 98–101), and cascading *Chanan* (YD 92:1–4, hit piece + rest of pot). |
| `HalachaLib/YorehDeah/NatBarNat.lean` | Multi-hop utensil flavor transfer, *Nat bar Nat d'Heteira* vs. *d'Issura*, *Davar Charif*, and *Eino Ben Yomo* (YD 95–96, 103). |
| `Tests/AxiomAndShitaAudit.lean` | Automatic full-environment `Lean.collectAxioms` gate (all `HalachaLib` theorems & definitions) + executable multi-Siman CLI. |
| `CONTRIBUTING.md` | Lean 4 & Halachic quality guardrails (exhaustive matching, monotonicity/tier-ceiling invariants, primary-source checklist). |

---

## Roadmap

- **Compound Kitchen Pipeline:** Chain `NatBarNat` → `Taaruvos` → `Siman87` into multi-step utensil-and-pot cascades where 3+ *machlokos* interact simultaneously.
- **Formal *Lomdus* / *Sfek Sfeika* Engine (Shach YD 110):** Model *Chazakah*, *Rov*, *Mithapech*, and competing *chakiros* (*Shach* vs. *R' Shimon Shkop*) to verify and discover *nafkah minahs*.
- **Temporal Halacha (YD Siman 89):** Event-timeline state machine for waiting between meat and dairy (*kinuach v'hadachah*, *tavshil shel basar*, aged cheese, 1/3/6-hour *minhagim*).
- **Golden *Teshuvos* Benchmark:** Cross-check formalizations against classic *she'eilos* from *Nosei Keilim* and modern *Poskim* to audit halachic fidelity, not just internal consistency.

---

## Contributing

Contributions from **both** worlds are deeply welcome—see [CONTRIBUTING.md](CONTRIBUTING.md) for our Lean 4 and halachic fidelity guardrails:
- ***Talmidei Chachamim* & Halacha Reviewers:** Open an issue whenever a modeled rule misses a nuance in *Shulchan Aruch*, *Rema*, *Shach*, *Taz*, or *Pri Megadim*—or suggest classic *she'eilos* for our golden test suite.
- **Lean 4 / Formal-Methods Engineers:** Help extend the declarative proof systems, sharpen automation/tactics, or build new *Simanim* and *Lomdus* modules. Every PR is automatically checked by CI with `-DwarningAsError=true` and an automatic full-environment `Lean.collectAxioms` scan guaranteeing `0 sorry`, `0 trustCompiler`, `0 custom axioms`, and zero warnings.

## License

Apache-2.0 — see [LICENSE](LICENSE).
