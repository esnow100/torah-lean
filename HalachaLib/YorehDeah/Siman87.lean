import HalachaLib.Spec.YorehDeah.Siman87
import HalachaLib.Text.YorehDeah.Siman87
import HalachaLib.Proofs.YorehDeah.Siman87

/-!
# `HalachaLib.YorehDeah.Siman87` — Backward-Compatible Re-Export Shim

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for SA & Rema YD 87:1–11:
- `HalachaLib.Spec.YorehDeah.Siman87` — pure halachic specification + verbatim Hebrew SA & Rema
  organized into isolated `Seif01`…`Seif11` micro-modules (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman87` — display formatters, 7 `DisputeMeta` labels, 44 `SourceAnchor`
  cards, scope boundaries, and rennet citation adapter (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman87` — constructive `Type`-valued derivations, soundness &
  completeness theorems, *L'Kuli Alma* universality proofs, and 4-part `PsakReceipt` entrypoints.
-/
