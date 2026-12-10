import HalachaLib.Spec.YorehDeah.NatBarNat
import HalachaLib.Text.YorehDeah.NatBarNat
import HalachaLib.Proofs.YorehDeah.NatBarNat

/-!
# `HalachaLib.YorehDeah.NatBarNat` — Backward-Compatible Re-Export Shim

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Simanim 95–96 & 103 (*Nat bar Nat*, *Davar Charif*, and *Eino Ben Yomo*):
- `HalachaLib.Spec.YorehDeah.NatBarNat` — pure, human-auditable halachic specification + verbatim Hebrew SA & Rema
  organized into isolated `Seif95_1_2`, `Seif96`, and `Seif103_5_6` micro-modules (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.NatBarNat` — display formatters, 2 `DisputeMeta` cards, 22 `SourceAnchor` cards,
  scope boundaries, and thin `ScopedVerdict` citation adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.NatBarNat` — constructive `Type`-valued derivations (`CookInUtensilDeriv`,
  `NatBarNatDeriv`), strong soundness theorems, safety/monotonicity invariants, *L'Kuli Alma* universality proofs,
  and 4-part `PsakReceipt` entrypoints.
-/
