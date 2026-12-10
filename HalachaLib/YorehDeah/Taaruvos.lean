import HalachaLib.Spec.YorehDeah.Taaruvos
import HalachaLib.Text.YorehDeah.Taaruvos
import HalachaLib.Proofs.YorehDeah.Taaruvos

/-!
# `HalachaLib.YorehDeah.Taaruvos` — Backward-Compatible Re-Export Shim

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Simanim 92 & 98–101 (*Ta'aruvos*, *Bitul b'Shishim*, and *Chanan*):
- `HalachaLib.Spec.YorehDeah.Taaruvos` — pure, human-auditable halachic specification + verbatim Hebrew SA & Rema
  organized into isolated `Seif92_1_4`, `Seif98_99`, and `Seif100_101` micro-modules (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Taaruvos` — display formatters, `DisputeMeta` card, 18 `SourceAnchor` cards,
  scope boundaries, and thin `ScopedVerdict` citation adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Taaruvos` — constructive `Type`-valued derivations (`PotBitulDeriv`, `ChananDeriv`),
  strong soundness theorems, arithmetic/structural invariants, *L'Kuli Alma* universality proofs, and 4-part `PsakReceipt` entrypoints.
-/
