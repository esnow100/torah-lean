import HalachaLib.Spec.YorehDeah.Siman96
import HalachaLib.Text.YorehDeah.Siman96
import HalachaLib.Proofs.YorehDeah.Siman96

/-!
# `HalachaLib.YorehDeah.Siman96` — Re-Export Barrel (SA & Rema YD 96:1 & 96:3)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 96 (*Davar Charif*, SA & Rema YD 96:1 & 96:3):
- `HalachaLib.Spec.YorehDeah.Siman96` — pure halachic specification split into `Seif01` & `Seif03`
  with verbatim Hebrew SA/Rema above every se'if function (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman96` — `disputeCharifRejuvenatesEinoBenYomo` (PR #5 Audit #10),
  `SourceAnchor` cards, scope boundaries, and `CharifBbcOutcome.toScopedVerdict` adapter (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman96` — constructive derivation, soundness, 60× boundary, tier-ceiling, and monotonicity proofs.
-/
