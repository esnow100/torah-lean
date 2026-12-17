import HalachaLib.Spec.YorehDeah.Siman95
import HalachaLib.Text.YorehDeah.Siman95
import HalachaLib.Proofs.YorehDeah.Siman95

/-!
# `HalachaLib.YorehDeah.Siman95` — Re-Export Barrel (SA & Rema YD 95:1–2)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 95 (*Nat bar Nat d'Heteira* vs. *d'Issura*, Direct Residue *B'Ein* with 60× limits, and
Rema's *Davar Charif* rule, SA & Rema YD 95:1–2):
- `HalachaLib.Spec.YorehDeah.Siman95` — pure halachic specification split into `Seif01` & `Seif02`
  with verbatim Hebrew SA/Rema above every se'if function (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman95` — `disputeNatBarNatLchatchila`, `SourceAnchor` cards,
  scope boundaries, and `ScopedVerdict` adapters (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman95` — constructive derivations, trace equivalence, and per-Siman theorems.
-/
