---
name: text-drift-audit
description: Tier-2 text-vs-code drift audit for torah-lean. Audits HalachaLib/Text/* (SourceAnchor cards, DisputeMeta display labels, .pretty formatters, and TCB scope lists) against HalachaLib/Spec/* and docs/sources/YD_anchors.md without reading Proofs/.
---

# Tier-2 Text-vs-Code Drift Audit Skill (`torah-lean`)

Use this skill to perform a fast, focused audit of **Tier 2 (`HalachaLib/Text/`)** whenever a Siman's `Text/` file, `Text/Ontology.lean`, or `docs/sources/YD_anchors.md` is added or modified.

> **Why this is separate from `halacha-boundary-audit`:**
> - **Tier 1 (`Spec/`)** is audited by a *Talmid Chacham* against the verbatim Hebrew *Shulchan Aruch* & *Rema*.
> - **Tier 2 (`Text/`)** is audited by an LLM or engineer for **text-vs-code drift** — verifying that English `.pretty` labels, `SourceAnchor` cards, `DisputeMeta` descriptions, and `checkedDomains`/`uncheckedDomains` strings faithfully reflect the Lean constructors and primary-source catalog.
> - **Tier 3 (`Proofs/`)** is verified mechanically by the Lean 4 kernel (`0 sorry`, `0 custom axioms`).

---

## 5-Point Tier-2 Audit Checklist

### 1. One-Way Boundary Check
- Confirm `HalachaLib/Text/**` imports ONLY `Core`, `Ontology`, `Text.*`, and `Spec.*` — **NEVER** `Proofs.*`, `Pipelines.*`, `Tests.*`, or `Cli.*`.
- Confirm `HalachaLib/Spec/**` has **ZERO** code string literals, `SourceAnchor` cards, `DisputeMeta` labels, or `.pretty` formatters, and never imports `Text.*`, `Proofs.*`, `Pipelines.*`, `Tests.*`, or `Cli.*`.

### 2. `.pretty` Formatter Faithfulness (`Text/Ontology.lean`, `Text/<Chelek>/SimanXX.lean`)
- Check every constructor of every domain `inductive` / `structure`:
  - Is matching 100% exhaustive (zero `_ =>` wildcards)?
  - Does every English/transliterated string accurately describe its constructor (no swapped labels like `vadaiTrue` vs. `vadaiFalse`, `attachedToGidin = true` vs. `false`, `karush` vs. `tzalul`)?
  - Are species descriptions delegated to `MeatPortion.pretty` / `MammalKind.pretty` (NEVER hardcoding `"beef"` or `"kosher livestock"` for poultry/game)?
  - Are irrelevant scenario facts suppressed (e.g., no 60× threshold printed for `karush` or locked pots; hit-piece status surfaced on *Chanan*)?

### 3. `DisputeMeta` Polarity & Attribution Audit
- For every `DisputeMeta` record (`dispute*`):
  - Check the corresponding `class *Rule` field in `Spec/` and verify that `trueLabel` / `trueAnchors` match `field = true` and `falseLabel` / `falseAnchors` match `field = false`! *(A flipped `trueLabel`/`falseLabel` would invert Mechaber and Rema in every printed Teshuvah!)*
  - Verify `NamedPosek.shita*` settings in `Spec/` and `canonicalProfiles` in `Tests/AxiomAndShitaAudit.lean` agree with `trueAnchors` and `falseAnchors` in `Text/` (e.g., Shach YD 87:6 in `disputeMarisAyinOnDerabanan.trueAnchors`, Mechaber BY in `disputeCharifEinoBenYomo.trueAnchors`).

### 4. `SourceAnchor` & Catalog Sync Audit (`docs/sources/YD_anchors.md`)
- Verify **100% verbatim ID sync**:
  - Every `SourceAnchor.id` in `HalachaLib/` appears verbatim in `docs/sources/YD_anchors.md`.
  - Every `DisputeMeta.id` in `HalachaLib/` appears verbatim in `docs/sources/YD_anchors.md`.
  - Zero phantom/stale IDs remain in `docs/sources/YD_anchors.md`.
- Verify `corpus` and `division` match the actual author (e.g., do NOT attribute a *Shach* s.k. 10 chumra or *Rema* 87:10 gloss to `SA`, or *chalav chayah* to `SA YD 87:3`).
- Verify Step-1 intermediate transfer anchors describe transfer mechanics neutrally without hardcoding Step-2 `cold` or `b'dieved` verdicts, and confirm zero empty citations via `lake exe ExhaustiveHarness`.

### 5. Scope & TCB String Exact-Match Audit
- Confirm every string in `<module>CheckedDomains` matches the corresponding string in `CompoundPsak.allKitchenDomains` **character-for-character** so `composeCompoundReceipt` cleanly cancels checked domains out of `uncheckedDomains` (no domain ever listed as BOTH checked and unchecked!).
- Confirm `assumedMetzius` honestly lists every unmodeled *metzius* assumption.

---

## Automated Verification Command

Run this quick sync check + guard script + exhaustive wording/citation sweep:
```bash
./ci/audit_guards.sh
lake exe ExhaustiveHarness
lake exe AskPsak --smoke
```
And report any polarity flips, stale/uncatalogued anchor IDs, mismatched domain strings, or misleading `.pretty` descriptions.
