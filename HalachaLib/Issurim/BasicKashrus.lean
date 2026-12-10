import HalachaLib.Spec.BasicKashrus
import HalachaLib.Proofs.BasicKashrus

/-!
# `HalachaLib.Issurim.BasicKashrus` — Backward-Compatible Re-Export Shim

Re-exports the split `Spec/` + `Proofs/` architecture for baseline *Ma'achalos Asuros* & *Dam*:
- `HalachaLib.Spec.BasicKashrus` — pure, human-auditable halachic specification (zero proof imports).
- `HalachaLib.Proofs.BasicKashrus` — constructive derivations, fine-grained severity rungs, and safety/soundness theorems.
-/
