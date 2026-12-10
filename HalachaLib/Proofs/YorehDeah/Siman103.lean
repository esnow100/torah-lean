import HalachaLib.Spec.YorehDeah.Siman103
import HalachaLib.Text.YorehDeah.Siman103

/-!
# `HalachaLib.Proofs.YorehDeah.Siman103` — Derivations & Soundness Proofs (SA & Rema YD 103:5–6)

Per-Siman constructive `Type`-valued derivations (`LifgamIssurDeriv`), exact soundness theorem,
transfer-classification invariants, and *Nat Lifgam* tier-ceiling / *L'Kuli Alma* proofs for
SA & Rema YD 103:5–6.

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman103` and
`HalachaLib.Text.YorehDeah.Siman103` via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivation (`LifgamIssurDeriv`) -/

/-- Constructive derivation for stale *Nat Lifgam* flavor from an *Eino Ben Yomo* non-kosher pot (SA YD 103:5). -/
inductive LifgamIssurDeriv (iss : IssurId) (ctx : RulingContext) : ScopedVerdict → Type where
  | bdieved (h : ctx = .bdieved) :
      LifgamIssurDeriv iss ctx
        (.notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation)
  | lchatchila (h : ctx = .lchatchila) :
      LifgamIssurDeriv iss ctx
        (.applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation)

def deriveLifgamIssur (iss : IssurId) (ctx : RulingContext) :
    Σ v : ScopedVerdict, LifgamIssurDeriv iss ctx v :=
  match ctx with
  | .bdieved    => ⟨_, .bdieved rfl⟩
  | .lchatchila => ⟨_, .lchatchila rfl⟩

theorem deriveLifgamIssur_eq_eval (iss : IssurId) (ctx : RulingContext) :
    (deriveLifgamIssur iss ctx).1 = Seif05_06.evalLifgamIssur iss ctx := by
  cases ctx <;> rfl

/-! ## 2. *Nat Lifgam* & Utensil-Transfer Invariants -/

/-- *Eino Ben Yomo* non-kosher pot (*Nat Lifgam*) is `MUTAR` *b'dieved* *L'Kuli Alma* (SA YD 103:5). -/
theorem lifgam_issur_bdieved_mutar (iss : IssurId) :
    (Seif05_06.evalLifgamIssur iss .bdieved).floorRuling = .mutar := rfl

/-- Using an *Eino Ben Yomo* non-kosher pot *l'chatchila* is `ASSUR (D'Rabbanan)` (*gezeirah atu Ben Yomo*). -/
theorem lifgam_issur_lchatchila_derabanan (iss : IssurId) :
    (Seif05_06.evalLifgamIssur iss .lchatchila).floorRuling = .assur .derabanan := rfl

/-- *Nat Lifgam* from an *Eino Ben Yomo* non-kosher pot is NEVER *D'Oraisa* (tier ceiling). -/
theorem lifgam_issur_never_doraisa (iss : IssurId) (ctx : RulingContext) :
    (Seif05_06.evalLifgamIssur iss ctx).floorRuling ≠ .assur .doraisa := by
  cases ctx <;>
    simp [Seif05_06.evalLifgamIssur, Seif05_06.evalLifgamIssurOutcome,
          Seif05_06.LifgamIssurOutcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- A pareve utensil ALWAYS transfers `.none` regardless of recency, residue, or `isCharif`. -/
theorem classifyUtensilTransfer_pareve_none
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (benYomo dirty isCharif : Bool) :
    Seif05_06.classifyUtensilTransfer ⟨.pareve, benYomo, dirty⟩ isCharif = .none := rfl

/-- Any non-pareve utensil with tangible residue (`hasActualResidueBein = true`) transfers
`.directResidue` regardless of 24-hour age, `isCharif`, or *shita*. -/
theorem classifyUtensilTransfer_dirty_direct
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (k : FlavorKind) (hk : k ≠ .pareve) (benYomo isCharif : Bool) :
    Seif05_06.classifyUtensilTransfer ⟨k, benYomo, true⟩ isCharif = .directResidue k := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => rfl

/-- Any clean *Eino Ben Yomo* non-pareve utensil cooked with non-charif food ALWAYS transfers
`.lifgamStale` *L'Kuli Alma* (SA YD 103:5). -/
theorem classifyUtensilTransfer_eino_ben_yomo_non_charif_lifgam
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (k : FlavorKind) (hk : k ≠ .pareve) :
    Seif05_06.classifyUtensilTransfer ⟨k, false, false⟩ false = .lifgamStale k := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => rfl

/-- Exact Rema vs. Mechaber split on *Davar Charif* in a clean *Eino Ben Yomo* non-pareve utensil (YD 103:6 & 96):
- Rema (`true`) rejuvenates to `.fullDegreeFromCharif k`,
- Mechaber (`false`) keeps `.lifgamStale k`. -/
theorem classifyUtensilTransfer_eino_ben_yomo_charif_split
    (k : FlavorKind) (hk : k ≠ .pareve) :
    (letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     Seif05_06.classifyUtensilTransfer ⟨k, false, false⟩ true = .fullDegreeFromCharif k) ∧
    (letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     Seif05_06.classifyUtensilTransfer ⟨k, false, false⟩ true = .lifgamStale k) := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => exact ⟨rfl, rfl⟩

end HalachaLib.YorehDeah.Siman103
