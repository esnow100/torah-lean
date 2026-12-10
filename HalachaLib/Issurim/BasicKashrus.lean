import HalachaLib.Spec.BasicKashrus
import HalachaLib.Text.BasicKashrus
import HalachaLib.Proofs.BasicKashrus

/-!
# `HalachaLib.Issurim.BasicKashrus` — Backward-Compatible Re-Export Shim

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for baseline *Ma'achalos Asuros* & *Dam*:
- `HalachaLib.Spec.BasicKashrus` — pure, human-auditable halachic specification + verbatim Hebrew SA
  organized into isolated `Seif66_1_9_10`, `Seif79_1`, and `Seif81_1_7` micro-modules (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.BasicKashrus` — 12 canonical `SourceAnchor` cards and thin `ScopedVerdict` citation adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.BasicKashrus` — constructive derivations, fine-grained severity rungs, and safety/soundness theorems.
-/
