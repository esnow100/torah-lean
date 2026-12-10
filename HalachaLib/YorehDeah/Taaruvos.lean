import HalachaLib.Spec.YorehDeah.Taaruvos
import HalachaLib.Proofs.YorehDeah.Taaruvos

/-!
# `HalachaLib.YorehDeah.Taaruvos` — Backward-Compatible Re-Export Shim

Re-exports the split `Spec/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Simanim 92 & 98–101 (*Ta'aruvos*, *Bitul b'Shishim*, and *Chanan*):
- `HalachaLib.Spec.YorehDeah.Taaruvos` — pure, human-auditable halachic specification
  organized into isolated `Seif92_1_4`, `Seif98_99`, and `Seif100_101` micro-modules
  (strictly zero imports from `Proofs/`).
- `HalachaLib.Proofs.YorehDeah.Taaruvos` — constructive `Type`-valued derivations
  (`PotBitulDeriv`, `ChananDeriv`), strong soundness theorems, arithmetic/structural
  invariants, *L'Kuli Alma* universality proofs, and 4-part `PsakReceipt` entrypoints.
-/
