import HalachaLib.Spec.YorehDeah.Siman103
import HalachaLib.Text.YorehDeah.Siman103

/-!
# `HalachaLib.Proofs.YorehDeah.Siman103` — Derivations & Soundness Proofs (SA & Rema YD 103:5–6)

Per-Siman constructive `Type`-valued derivations (`EinoBenYomoDeriv`, `CharifEinoBenYomoTreifDeriv`),
exact soundness theorems, SA/Rema 103:5 citation invariants, SA 103:6 60× boundary proofs, and
transfer-classification invariants for SA & Rema YD 103:5 (`Seif05`) & 103:6 (`Seif06`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman103` and
`HalachaLib.Text.YorehDeah.Siman103` via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman103

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivations (`Seif05` & `Seif06`) -/

/-- Constructive derivation for *Eino Ben Yomo* (*Nat Lifgam*, SA & Rema YD 103:5). -/
inductive EinoBenYomoDeriv (pot : Utensil) (query : UtensilQuery) : ScopedVerdict → Type where
  | issur_cook_lchatchila
      (iss : IssurId) (habs : pot.absorbed = .nonKosherIssur iss)
      (hq : query = .cookLchatchilaInPot) :
      EinoBenYomoDeriv pot query
        (.applies iss .derabanan anchorYD103_5_eino_ben_yomo_issur_lchatchila.toCitation)
  | issur_already_cooked_clean
      (iss : IssurId) (ctx : RulingContext)
      (habs : pot.absorbed = .nonKosherIssur iss)
      (hq : query = .eatAlreadyCookedFood ctx)
      (hclean : pot.hasActualResidueBein = false) :
      EinoBenYomoDeriv pot query
        (.notApplicable iss anchorYD103_5_eino_ben_yomo_issur_bdieved.toCitation)
  | issur_already_cooked_dirty_60x
      (iss : IssurId) (ctx : RulingContext)
      (habs : pot.absorbed = .nonKosherIssur iss)
      (hq : query = .eatAlreadyCookedFood ctx)
      (hdirty : pot.hasActualResidueBein = true) :
      EinoBenYomoDeriv pot query
        (.notApplicable iss anchorYD103_5_eino_ben_yomo_issur_dirty_60x.toCitation)
  | pareve_no_conflict
      (habs : pot.absorbed = .pareve) :
      EinoBenYomoDeriv pot query
        (.notApplicable .basarBeChalav anchorYD103_5_pareve_no_conflict.toCitation)
  | bbc_clean
      (habs : pot.absorbed = .meat ∨ pot.absorbed = .dairy)
      (hclean : pot.hasActualResidueBein = false) :
      EinoBenYomoDeriv pot query
        (.notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc.toCitation)
  | bbc_dirty_60x
      (habs : pot.absorbed = .meat ∨ pot.absorbed = .dairy)
      (hdirty : pot.hasActualResidueBein = true) :
      EinoBenYomoDeriv pot query
        (.notApplicable .basarBeChalav anchorYD103_5_eino_ben_yomo_bbc_dirty_60x.toCitation)

def deriveEinoBenYomo (pot : Utensil) (query : UtensilQuery) :
    Σ v : ScopedVerdict, EinoBenYomoDeriv pot query v :=
  match habs : pot.absorbed with
  | .nonKosherIssur iss =>
    match query with
    | .cookLchatchilaInPot => ⟨_, .issur_cook_lchatchila iss habs rfl⟩
    | .eatAlreadyCookedFood .lchatchila =>
      match hdirty : pot.hasActualResidueBein with
      | true  => ⟨_, .issur_already_cooked_dirty_60x iss .lchatchila habs rfl hdirty⟩
      | false => ⟨_, .issur_already_cooked_clean iss .lchatchila habs rfl hdirty⟩
    | .eatAlreadyCookedFood .bdieved =>
      match hdirty : pot.hasActualResidueBein with
      | true  => ⟨_, .issur_already_cooked_dirty_60x iss .bdieved habs rfl hdirty⟩
      | false => ⟨_, .issur_already_cooked_clean iss .bdieved habs rfl hdirty⟩
  | .pareve => ⟨_, .pareve_no_conflict habs⟩
  | .meat =>
    match hdirty : pot.hasActualResidueBein with
    | true  => ⟨_, .bbc_dirty_60x (Or.inl habs) hdirty⟩
    | false => ⟨_, .bbc_clean (Or.inl habs) hdirty⟩
  | .dairy =>
    match hdirty : pot.hasActualResidueBein with
    | true  => ⟨_, .bbc_dirty_60x (Or.inr habs) hdirty⟩
    | false => ⟨_, .bbc_clean (Or.inr habs) hdirty⟩

theorem deriveEinoBenYomo_eq_eval (pot : Utensil) (query : UtensilQuery) :
    (deriveEinoBenYomo pot query).1 = Seif05.evalEinoBenYomo pot query := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | nonKosherIssur iss =>
    cases query with
    | cookLchatchilaInPot => rfl
    | eatAlreadyCookedFood ctx => cases ctx <;> cases dirty <;> rfl
  | pareve => rfl
  | meat | dairy => cases dirty <;> rfl

/-- Constructive derivation for *Davar Charif* in an *Eino Ben Yomo* non-kosher pot (SA YD 103:6). -/
inductive CharifEinoBenYomoTreifDeriv
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) : ScopedVerdict → Type where
  | sixty_cook_lchatchila
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .cookLchatchilaInPot) :
      CharifEinoBenYomoTreifDeriv iss query vols effectiveResidue
        (.applies iss .derabanan anchorYD103_6_charif_treif_60x_cook_lchatchila.toCitation)
  | sixty_already_cooked
      (ctx : RulingContext)
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .eatAlreadyCookedFood ctx) :
      CharifEinoBenYomoTreifDeriv iss query vols effectiveResidue
        (.notApplicable iss anchorYD103_6_charif_treif_60x_already_cooked.toCitation)
  | below_sixty
      (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false) :
      CharifEinoBenYomoTreifDeriv iss query vols effectiveResidue
        (.applies iss .doraisa anchorYD103_6_charif_treif_below_60x.toCitation)

def deriveCharifInEinoBenYomoTreif
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols := {}) (effectiveResidue : Nat := 0) :
    Σ v : ScopedVerdict, CharifEinoBenYomoTreifDeriv iss query vols effectiveResidue v :=
  match h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | false => ⟨_, .below_sixty h60⟩
  | true =>
    match query with
    | .cookLchatchilaInPot => ⟨_, .sixty_cook_lchatchila h60 rfl⟩
    | .eatAlreadyCookedFood .lchatchila => ⟨_, .sixty_already_cooked .lchatchila h60 rfl⟩
    | .eatAlreadyCookedFood .bdieved => ⟨_, .sixty_already_cooked .bdieved h60 rfl⟩

theorem deriveCharifInEinoBenYomoTreif_eq_eval
    (iss : IssurId) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (deriveCharifInEinoBenYomoTreif iss query vols effectiveResidue).1 =
      Seif06.evalCharifInEinoBenYomoTreif iss query vols effectiveResidue := by
  unfold deriveCharifInEinoBenYomoTreif Seif06.evalCharifInEinoBenYomoTreif
    Seif06.seif_103_6_charifInEinoBenYomoTreif
  split
  · next h60 => simp [h60, Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict]
  · next h60 =>
    cases query with
    | cookLchatchilaInPot => simp [h60, Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict]
    | eatAlreadyCookedFood ctx =>
      cases ctx <;> simp [h60, Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict]

/-! ## 2. *Nat Lifgam*, Citation Fidelity, 60× Boundary & Utensil-Transfer Invariants -/

/-- PR #5 Audit #3b (SA YD 103:5): Food already cooked in a clean *Eino Ben Yomo* treif pot
is `MUTAR` (even if `eatWithCompanionCtx = .lchatchila`) and cites `"SA YD 103:5"`, while
cooking *l'chatchila* (`cookLchatchilaInPot`) is `ASSUR (D'Rabbanan)`. -/
theorem seif_103_5_clean_treif_query_split (iss : IssurId) (ctx : RulingContext) :
    (Seif05.evalEinoBenYomo ⟨.nonKosherIssur iss, false, false⟩ (.eatAlreadyCookedFood ctx)).floorRuling = .mutar ∧
    (Seif05.evalEinoBenYomo ⟨.nonKosherIssur iss, false, false⟩ (.eatAlreadyCookedFood ctx)).citation.source = "SA YD 103:5" ∧
    (Seif05.evalEinoBenYomo ⟨.nonKosherIssur iss, false, false⟩ .cookLchatchilaInPot).floorRuling = .assur .derabanan := by
  cases ctx <;> exact ⟨rfl, rfl, rfl⟩

/-- PR #5 Audit #3b / #4 (Rema YD 103:5): Already-cooked food in a dirty *Eino Ben Yomo* treif pot
whose residue was nullified in 60× is `MUTAR` and cites `"Rema YD 103:5"`. -/
theorem seif_103_5_dirty_60x_cites_rema (iss : IssurId) (ctx : RulingContext) :
    (Seif05.evalEinoBenYomo ⟨.nonKosherIssur iss, false, true⟩ (.eatAlreadyCookedFood ctx)).floorRuling = .mutar ∧
    (Seif05.evalEinoBenYomo ⟨.nonKosherIssur iss, false, true⟩ (.eatAlreadyCookedFood ctx)).citation.source = "Rema YD 103:5" := by
  cases ctx <;> exact ⟨rfl, rfl⟩

/-- *Nat Lifgam* (`seif_103_5_einoBenYomo`) is NEVER *D'Oraisa* (tier ceiling). -/
theorem seif_103_5_never_doraisa (pot : Utensil) (query : UtensilQuery) :
    (Seif05.evalEinoBenYomo pot query).floorRuling ≠ .assur .doraisa := by
  rcases pot with ⟨abs, byo, dirty⟩
  cases abs with
  | pareve =>
    simp [Seif05.evalEinoBenYomo, Seif05.seif_103_5_einoBenYomo,
          Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
  | meat | dairy =>
    cases dirty <;>
      simp [Seif05.evalEinoBenYomo, Seif05.seif_103_5_einoBenYomo,
            Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
  | nonKosherIssur iss =>
    cases query with
    | cookLchatchilaInPot =>
      simp [Seif05.evalEinoBenYomo, Seif05.seif_103_5_einoBenYomo,
            Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]
    | eatAlreadyCookedFood ctx =>
      cases ctx <;> cases dirty <;>
        simp [Seif05.evalEinoBenYomo, Seif05.seif_103_5_einoBenYomo,
              Seif05.EinoBenYomoOutcome.toScopedVerdict, ScopedVerdict.floorRuling]

/-- SA YD 103:6 — Exact 60× boundary for *Davar Charif* in an *Eino Ben Yomo* treif pot. -/
theorem seif_103_6_60x_boundary
    (iss : IssurId) (ctx : RulingContext)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true →
      (Seif06.evalCharifInEinoBenYomoTreif iss (.eatAlreadyCookedFood ctx) vols effectiveResidue).floorRuling = .mutar ∧
      (Seif06.evalCharifInEinoBenYomoTreif iss .cookLchatchilaInPot vols effectiveResidue).floorRuling = .assur .derabanan) ∧
    (hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false →
      (Seif06.evalCharifInEinoBenYomoTreif iss (.eatAlreadyCookedFood ctx) vols effectiveResidue).floorRuling = .assur .doraisa) := by
  constructor
  · intro h60
    cases ctx <;>
      exact ⟨by simp [Seif06.evalCharifInEinoBenYomoTreif, Seif06.seif_103_6_charifInEinoBenYomoTreif,
                      Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h60],
             by simp [Seif06.evalCharifInEinoBenYomoTreif, Seif06.seif_103_6_charifInEinoBenYomoTreif,
                      Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict, ScopedVerdict.floorRuling, h60]⟩
  · intro hno60
    simp [Seif06.evalCharifInEinoBenYomoTreif, Seif06.seif_103_6_charifInEinoBenYomoTreif,
          Seif06.CharifEinoBenYomoTreifOutcome.toScopedVerdict, ScopedVerdict.floorRuling, hno60]

/-- A pareve utensil ALWAYS transfers `.none` regardless of recency, residue, or `isCharif`. -/
theorem classifyUtensilTransfer_pareve_none
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (benYomo dirty isCharif : Bool) :
    Seif06.classifyUtensilTransfer ⟨.pareve, benYomo, dirty⟩ isCharif = .none := rfl

/-- Any non-pareve utensil with tangible residue (`hasActualResidueBein = true`) transfers
`.directResidue` regardless of 24-hour age, `isCharif`, or *shita*. -/
theorem classifyUtensilTransfer_dirty_direct
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (k : FlavorKind) (hk : k ≠ .pareve) (benYomo isCharif : Bool) :
    Seif06.classifyUtensilTransfer ⟨k, benYomo, true⟩ isCharif = .directResidue k := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => rfl

/-- Any clean *Eino Ben Yomo* non-pareve utensil cooked with non-charif food ALWAYS transfers
`.lifgamStale` *L'Kuli Alma* (SA YD 103:5). -/
theorem classifyUtensilTransfer_eino_ben_yomo_non_charif_lifgam
    [Siman96.CharifRejuvenatesEinoBenYomoRule]
    (k : FlavorKind) (hk : k ≠ .pareve) :
    Seif06.classifyUtensilTransfer ⟨k, false, false⟩ false = .lifgamStale k := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => rfl

/-- Exact split on *Davar Charif* in a clean *Eino Ben Yomo* non-pareve utensil (YD 103:6 & 96:3):
- `true` (Mechaber BY SA 103:6 & Rema YD 95:2 / 96:1) rejuvenates to `.fullDegreeFromCharif k`,
- `false` (lenient non-knife opinions) keeps `.lifgamStale k`. -/
theorem classifyUtensilTransfer_eino_ben_yomo_charif_split
    (k : FlavorKind) (hk : k ≠ .pareve) :
    (letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     Seif06.classifyUtensilTransfer ⟨k, false, false⟩ true = .fullDegreeFromCharif k) ∧
    (letI : Siman96.CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     Seif06.classifyUtensilTransfer ⟨k, false, false⟩ true = .lifgamStale k) := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => exact ⟨rfl, rfl⟩

end HalachaLib.YorehDeah.Siman103
