import HalachaLib.Spec.YorehDeah.Siman96
import HalachaLib.Text.YorehDeah.Siman96
import HalachaLib.Proofs.YorehDeah.Siman96

/-!
# `HalachaLib.YorehDeah.Siman96` — Re-Export Barrel (SA & Rema YD 96:1–4)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 96 (*Davar Charif*, SA & Rema YD 96:1–4):
- `HalachaLib.Spec.YorehDeah.Siman96` — pure halachic specification + verbatim Hebrew `Seif01_04`
  (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman96` — `disputeCharifRejuvenatesEinoBenYomo`, 4 `SourceAnchor` cards,
  scope boundaries, and `CharifBbcOutcome.toScopedVerdict` adapter (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman96` — constructive derivation, soundness, tier-ceiling, and monotonicity proofs.
-/
