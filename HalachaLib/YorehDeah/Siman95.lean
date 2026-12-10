import HalachaLib.Spec.YorehDeah.Siman95
import HalachaLib.Text.YorehDeah.Siman95
import HalachaLib.Proofs.YorehDeah.Siman95

/-!
# `HalachaLib.YorehDeah.Siman95` — Re-Export Barrel (SA & Rema YD 95:1–2)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 95 (*Nat bar Nat d'Heteira* vs. *d'Issura* & Direct Residue *B'Ein*, SA & Rema YD 95:1–2):
- `HalachaLib.Spec.YorehDeah.Siman95` — pure halachic specification + verbatim Hebrew `Seif01_02`
  (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman95` — `disputeNatBarNatLchatchila`, 12 `SourceAnchor` cards,
  scope boundaries, and `ScopedVerdict` adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman95` — constructive derivations, trace equivalence, and per-Siman theorems.
-/
