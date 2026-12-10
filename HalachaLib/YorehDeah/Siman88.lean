import HalachaLib.Spec.YorehDeah.Siman88
import HalachaLib.Text.YorehDeah.Siman88
import HalachaLib.Proofs.YorehDeah.Siman88

/-!
# `HalachaLib.YorehDeah.Siman88` — Re-Export Barrel (SA & Rema YD 88:1–2)

Re-exports the 3-tier `Spec/` + `Text/` + `Proofs/` architecture for Shulchan Aruch Yoreh De'ah
Siman 88 (*Eating Meat & Dairy on the Same Table / Table Heker*, SA & Rema YD 88:1–2 + Shach s.k. 1–8 + Taz):
- `HalachaLib.Spec.YorehDeah.Siman88` — pure, human-auditable halachic specification + verbatim Hebrew
  organized into isolated `Seif01` and `Seif02` micro-modules (zero `Text/` or `Proofs/` imports).
- `HalachaLib.Text.YorehDeah.Siman88` — display formatters, 2 `DisputeMeta` cards, 13 `SourceAnchor` cards,
  scope boundaries, and `evalSiman88Verdict` citation adapter (zero `Proofs/` imports).
- `HalachaLib.Proofs.YorehDeah.Siman88` — constructive `Type`-valued derivations (`HekerRequirementDeriv`,
  `Siman88Deriv`), trace-guided `DisputeTree` evaluator, all 4 Rule B theorem classes, and 4-part `PsakReceipt` entrypoint.
-/
