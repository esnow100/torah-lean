import HalachaLib.Spec.YorehDeah.Siman103
import HalachaLib.Text.YorehDeah.Siman103
import HalachaLib.Proofs.YorehDeah.Siman103

/-!
# `HalachaLib.YorehDeah.Siman103` — Re-Export Barrel (SA & Rema YD 103:5–6)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 103 (*Eino Ben Yomo* / *Nat Lifgam* & *Charif* Rejuvenation, SA & Rema YD 103:5–6):
- `HalachaLib.Spec.YorehDeah.Siman103` — pure halachic specification + verbatim Hebrew `Seif05_06`
  (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman103` — 5 `SourceAnchor` cards, scope boundaries, and
  `LifgamIssurOutcome.toScopedVerdict` adapter (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman103` — constructive derivation, soundness, and transfer invariants.
-/
