import HalachaLib.Spec.YorehDeah.Siman99
import HalachaLib.Text.YorehDeah.Siman99

/-!
# `HalachaLib.Proofs.YorehDeah.Siman99` — Derivations & Soundness Proofs (YD 99:5 & *Ma'amid*)

All proof machinery for SA YD 99:5 (*Ein Mevatlin Issur L'Chatchila*, *k'nas* scope, and
*ולשאר כל אדם מותר*) and *Sole Ma'amid* (SA & Rema YD 87:11 / 99):
- Exact 4-case characterization across `PotQueryKind`
- Monotonicity (`einMevatlin_deliberate_never_weakens_accidental`)
- *Sole Ma'amid* lock-filter completeness & attribution soundness
- Constructive `EinMevatlinDeriv` and strong soundness (`deriveEinMevatlin_eq_eval`)

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman99` and `HalachaLib.Text.YorehDeah.Siman99`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman99

open HalachaLib

/-! ## 1. *Ein Mevatlin* & *Sole Ma'amid* Structural Theorems (SA YD 99:5) -/

/-- Exact 4-case characterization of `Seif05.evalEinMevatlinVerdict` across `PotQueryKind` (SA YD 99:5). -/
theorem sa_99_5_queryKind_four_cases (iss : IssurId) :
    (Seif05.evalEinMevatlinVerdict iss .eatAccidentalMixture).floorRuling = .mutar ∧
    (Seif05.evalEinMevatlinVerdict iss .deliberateMixLchatchila).floorRuling = .assur .derabanan ∧
    (Seif05.evalEinMevatlinVerdict iss (.eatAfterDeliberateBitul true)).floorRuling = .assur .derabanan ∧
    (Seif05.evalEinMevatlinVerdict iss (.eatAfterDeliberateBitul false)).floorRuling = .mutar := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Monotonicity (*Ein Mevatlin*):** Switching from accidental consumption to deliberate
mixing or nullifier/beneficiary consumption NEVER weakens the verdict severity. -/
theorem einMevatlin_deliberate_never_weakens_accidental (iss : IssurId) :
    (Seif05.evalEinMevatlinVerdict iss .eatAccidentalMixture).floorRuling.severity ≤
      (Seif05.evalEinMevatlinVerdict iss .deliberateMixLchatchila).floorRuling.severity ∧
    (Seif05.evalEinMevatlinVerdict iss .eatAccidentalMixture).floorRuling.severity ≤
      (Seif05.evalEinMevatlinVerdict iss (.eatAfterDeliberateBitul true)).floorRuling.severity := by
  simp [Seif05.evalEinMevatlinVerdict, Seif05.seif_99_5_einMevatlin,
        ScopedVerdict.floorRuling, Ruling.severity]

/-- Every positive-volume forbidden ingredient carrying `isSoleMaamid = true` is retained in
`soleMaamidLockedItems`. -/
theorem mem_soleMaamidLockedItems_of_mem
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ xs) (hforb : x.isForbidden = true)
    (hma : x.isSoleMaamid = true) (hpos : 0 < x.volume) :
    x ∈ soleMaamidLockedItems xs := by
  unfold soleMaamidLockedItems
  exact List.mem_filter.mpr ⟨hmem, by simp [hforb, hma, hpos]⟩

/-- Every ingredient in `soleMaamidLockedItems` genuinely carries `isForbidden`, `isSoleMaamid`,
and positive volume (`0 < x.volume`). -/
theorem soleMaamid_attribution_sound
    {x : PotIngredient} {xs : List PotIngredient}
    (hmem : x ∈ soleMaamidLockedItems xs) :
    x.isForbidden = true ∧ x.isSoleMaamid = true ∧ 0 < x.volume := by
  unfold soleMaamidLockedItems at hmem
  have h := (List.mem_filter.mp hmem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `hasSoleMaamidLock` fires if and only if `soleMaamidLockedItems` is non-empty. -/
theorem soleMaamid_lock_iff_nonempty (xs : List PotIngredient) :
    hasSoleMaamidLock xs = true ↔ (soleMaamidLockedItems xs).isEmpty = false := by
  unfold hasSoleMaamidLock soleMaamidLockedItems
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases h : (x.isForbidden && x.isSoleMaamid && decide (x.volume > 0)) <;> simp [h, ih]

/-! ## 2. Constructive `Type`-Valued Derivation (`EinMevatlinDeriv`) & Soundness -/

/-- Constructive `Type`-valued derivation for SA YD 99:5 *Ein Mevatlin Issur L'Chatchila*. -/
inductive EinMevatlinDeriv (iss : IssurId) (qk : PotQueryKind) : ScopedVerdict → Type where
  | permitted_accidental
      (h : qk = .eatAccidentalMixture) :
      EinMevatlinDeriv iss qk
        (.notApplicable iss
          ⟨"SA YD 98:1 & 99:5",
           "Accidental / b'shogeg mixture with 60x against each distinct issur is permitted (even l'chatchila to eat)"⟩)
  | forbidden_deliberate_lchatchila
      (h : qk = .deliberateMixLchatchila) :
      EinMevatlinDeriv iss qk
        (.applies iss .derabanan
          ⟨anchorYD99_5_ein_mevatlin.ref,
           "Ein Mevatlin Issur L'Chatchila: forbidden to intentionally mix or add heter to nullify an issur"⟩)
  | forbidden_knas_nullifier
      (h : qk = .eatAfterDeliberateBitul true) :
      EinMevatlinDeriv iss qk
        (.applies iss .derabanan
          ⟨anchorYD99_5_ein_mevatlin.ref,
           "Deliberate (b'meizid) nullification is forbidden (k'nas) to the nullifier and the beneficiary"⟩)
  | permitted_third_party
      (h : qk = .eatAfterDeliberateBitul false) :
      EinMevatlinDeriv iss qk
        (.notApplicable iss anchorYD99_5_others_permitted.toCitation)

/-- Exhaustive constructive deriver for SA YD 99:5 *Ein Mevatlin Issur L'Chatchila*. -/
def deriveEinMevatlin (iss : IssurId) (qk : PotQueryKind) :
    Σ v : ScopedVerdict, EinMevatlinDeriv iss qk v :=
  match qk with
  | .eatAccidentalMixture          => ⟨_, .permitted_accidental rfl⟩
  | .deliberateMixLchatchila       => ⟨_, .forbidden_deliberate_lchatchila rfl⟩
  | .eatAfterDeliberateBitul true  => ⟨_, .forbidden_knas_nullifier rfl⟩
  | .eatAfterDeliberateBitul false => ⟨_, .permitted_third_party rfl⟩

/-- **Strong Soundness Theorem (`EinMevatlinDeriv`):**
`deriveEinMevatlin` agrees with `Seif05.evalEinMevatlinVerdict` on `floorRuling` everywhere. -/
theorem deriveEinMevatlin_eq_eval (iss : IssurId) (qk : PotQueryKind) :
    (deriveEinMevatlin iss qk).1.floorRuling =
      (Seif05.evalEinMevatlinVerdict iss qk).floorRuling := by
  cases qk with
  | eatAccidentalMixture => rfl
  | deliberateMixLchatchila => rfl
  | eatAfterDeliberateBitul b => cases b <;> rfl

end HalachaLib.YorehDeah.Siman99
