import HalachaLib.Spec.YorehDeah.Siman103
import HalachaLib.Text.YorehDeah.Siman103
import HalachaLib.Proofs.YorehDeah.Siman103

/-!
# `HalachaLib.YorehDeah.Siman103` — Re-Export Barrel (SA & Rema YD 103:5–6)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 103 (*Eino Ben Yomo* / *Nat Lifgam*, Rema's 60× residue rule & *Charif* Rejuvenation,
SA & Rema YD 103:5–6):
- `HalachaLib.Spec.YorehDeah.Siman103` — pure halachic specification split into `Seif05` & `Seif06`
  with verbatim Hebrew SA/Rema above every se'if function (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman103` — `SourceAnchor` cards, `disputeCharifEinoBenYomo` re-export,
  scope boundaries, and `ScopedVerdict` adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman103` — constructive derivations, citation fidelity, 60× boundary, and transfer invariants.
-/
