import HalachaLib.Spec.YorehDeah.Siman96
import HalachaLib.Text.YorehDeah.Siman96

/-!
# `HalachaLib.Proofs.YorehDeah.Siman96` — Derivations & Soundness Proofs (SA & Rema YD 96:1 & 96:3)

Per-Siman constructive `Type`-valued derivations (`CharifBbcDeriv`), exact soundness theorem,
60× boundary proofs, tier-ceiling invariants, monotonicity proofs, and *Eino Ben Yomo* split
theorems for SA & Rema YD 96:1 (`Seif01`) & 96:3 (`Seif03`).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman96` and `HalachaLib.Text.YorehDeah.Siman96`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivation (`CharifBbcDeriv`) -/

/-- Constructive derivation for *Davar Charif* meat/dairy conflict with 60× check (SA YD 96:1 / Rema YD 95:2). -/
inductive CharifBbcDeriv
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) : CharifBbcOutcome → Type where
  | sixty_cook_lchatchila
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .cookLchatchilaInPot) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        (.sixtyFoldCookLchatchila potBenYomo)
  | sixty_rema_lchatchila
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .eatAlreadyCookedFood .lchatchila)
      (hbyo : potBenYomo = true) (hrule : natRule.permitsLchatchila = false) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .sixtyFoldRemaLchatchila
  | sixty_permitted_lchatchila
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .eatAlreadyCookedFood .lchatchila)
      (hok : potBenYomo = false ∨ natRule.permitsLchatchila = true) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .sixtyFoldPermittedLchatchila
  | sixty_permitted_bdieved
      (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true)
      (hq : query = .eatAlreadyCookedFood .bdieved) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .sixtyFoldPermittedBdieved
  | ben_yomo_cooked
      (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false)
      (hbyo : potBenYomo = true) (hcook : cookedWithCompanion = true) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .benYomoCooked
  | ben_yomo_cold
      (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false)
      (hbyo : potBenYomo = true) (hcold : cookedWithCompanion = false) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .benYomoCold
  | eino_ben_yomo
      (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false)
      (hbyo : potBenYomo = false) :
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue
        .einoBenYomo

def deriveCharif
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols := {}) (effectiveResidue : Nat := 0) :
    Σ out : CharifBbcOutcome,
      CharifBbcDeriv potBenYomo query cookedWithCompanion vols effectiveResidue out :=
  match h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | true =>
    match query with
    | .cookLchatchilaInPot => ⟨_, .sixty_cook_lchatchila h60 rfl⟩
    | .eatAlreadyCookedFood .bdieved => ⟨_, .sixty_permitted_bdieved h60 rfl⟩
    | .eatAlreadyCookedFood .lchatchila =>
      match potBenYomo with
      | false => ⟨_, .sixty_permitted_lchatchila h60 rfl (Or.inl rfl)⟩
      | true =>
        match hrule : natRule.permitsLchatchila with
        | false => ⟨_, .sixty_rema_lchatchila h60 rfl rfl hrule⟩
        | true  => ⟨_, .sixty_permitted_lchatchila h60 rfl (Or.inr hrule)⟩
  | false =>
    match potBenYomo with
    | false => ⟨_, .eino_ben_yomo h60 rfl⟩
    | true =>
      match cookedWithCompanion with
      | true  => ⟨_, .ben_yomo_cooked h60 rfl rfl⟩
      | false => ⟨_, .ben_yomo_cold h60 rfl rfl⟩

theorem deriveCharif_eq_eval
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (deriveCharif potBenYomo query cookedWithCompanion vols effectiveResidue).1 =
      Seif01.seif_96_1_charif potBenYomo query cookedWithCompanion vols effectiveResidue := by
  unfold deriveCharif Seif01.seif_96_1_charif
  rcases natRule with ⟨perm⟩
  split
  · next h60 =>
    cases query with
    | cookLchatchilaInPot => simp [h60]
    | eatAlreadyCookedFood ctx =>
      cases ctx <;> cases potBenYomo <;> cases perm <;> simp [h60]
  · next h60 =>
    cases potBenYomo <;> cases cookedWithCompanion <;> simp [h60]

/-! ## 2. Safety, 60× Boundary, Tier-Ceiling & Monotonicity Invariants -/

/-- Below 60×, any conflicting *Davar Charif* meat/dairy outcome is ALWAYS forbidden. -/
theorem charif_below60_always_assur
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat)
    (hno60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = false) :
    (Seif01.seif_96_1_charif potBenYomo query cookedWithCompanion vols effectiveResidue).floorRuling.isPermitted =
      false := by
  unfold Seif01.seif_96_1_charif
  rw [hno60]
  cases potBenYomo <;> cases cookedWithCompanion <;> rfl

/-- With ≥ 60×, already-cooked *Davar Charif* *b'dieved* is `MUTAR` *L'Kuli Alma* (SA YD 96:1 / Rema 95:2). -/
theorem charif_60x_bdieved_mutar
    [Siman95.NatBarNatLchatchilaRule]
    (potBenYomo cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat)
    (h60 : hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) = true) :
    (Seif01.seif_96_1_charif potBenYomo (.eatAlreadyCookedFood .bdieved) cookedWithCompanion vols effectiveResidue).floorRuling =
      .mutar := by
  simp [Seif01.seif_96_1_charif, Seif01.CharifBbcOutcome.floorRuling, h60]

/-- When NOT cooked together (`cookedWithCompanion = false`), *Davar Charif* meat/dairy conflict
is NEVER *D'Oraisa* (tier ceiling). -/
theorem charif_cold_never_doraisa
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (Seif01.seif_96_1_charif potBenYomo query false vols effectiveResidue).floorRuling ≠
      .assur .doraisa := by
  unfold Seif01.seif_96_1_charif
  rcases natRule with ⟨perm⟩
  cases hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | true =>
    cases query with
    | cookLchatchilaInPot => simp [Seif01.CharifBbcOutcome.floorRuling]
    | eatAlreadyCookedFood ctx =>
      cases ctx <;> cases potBenYomo <;> cases perm <;> simp [Seif01.CharifBbcOutcome.floorRuling]
  | false =>
    cases potBenYomo <;> simp [Seif01.CharifBbcOutcome.floorRuling]

/-- *Davar Charif* in an *Eino Ben Yomo* meat/dairy pot is NEVER *D'Oraisa* (tier ceiling). -/
theorem charif_eino_ben_yomo_never_doraisa
    [Siman95.NatBarNatLchatchilaRule]
    (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (Seif01.seif_96_1_charif false query cookedWithCompanion vols effectiveResidue).floorRuling ≠
      .assur .doraisa := by
  unfold Seif01.seif_96_1_charif
  cases hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | true =>
    cases query with
    | cookLchatchilaInPot => simp [Seif01.CharifBbcOutcome.floorRuling]
    | eatAlreadyCookedFood ctx => cases ctx <;> simp [Seif01.CharifBbcOutcome.floorRuling]
  | false => simp [Seif01.CharifBbcOutcome.floorRuling]

/-- Cooking with companion never weakens severity vs. eating cold. -/
theorem charif_cooking_never_weakens_ruling
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (potBenYomo : Bool) (query : UtensilQuery)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (Seif01.seif_96_1_charif potBenYomo query false vols effectiveResidue).floorRuling.severity ≤
    (Seif01.seif_96_1_charif potBenYomo query true vols effectiveResidue).floorRuling.severity := by
  unfold Seif01.seif_96_1_charif
  rcases natRule with ⟨perm⟩
  cases hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | true => exact Nat.le_refl _
  | false => cases potBenYomo <;> simp [Seif01.CharifBbcOutcome.floorRuling, Ruling.severity]

/-- A *Ben Yomo* utensil never yields a weaker *Charif* ruling than an *Eino Ben Yomo* utensil. -/
theorem charif_ben_yomo_never_weakens_ruling
    [natRule : Siman95.NatBarNatLchatchilaRule]
    (query : UtensilQuery) (cookedWithCompanion : Bool)
    (vols : UtensilCookingVols) (effectiveResidue : Nat) :
    (Seif01.seif_96_1_charif false query cookedWithCompanion vols effectiveResidue).floorRuling.severity ≤
    (Seif01.seif_96_1_charif true query cookedWithCompanion vols effectiveResidue).floorRuling.severity := by
  unfold Seif01.seif_96_1_charif
  rcases natRule with ⟨perm⟩
  cases hasSixtyFold vols.foodVol (effectiveResidue + vols.absorbedPotVol) with
  | true =>
    cases query with
    | cookLchatchilaInPot => exact Nat.le_refl _
    | eatAlreadyCookedFood ctx =>
      cases ctx <;> cases perm <;> simp [Seif01.CharifBbcOutcome.floorRuling, Ruling.severity]
  | false => cases cookedWithCompanion <;> simp [Seif01.CharifBbcOutcome.floorRuling, Ruling.severity]

/-- `CharifBbcOutcome.toScopedVerdict` preserves `floorRuling` identically for any anchors. -/
theorem charifBbcOutcome_toScopedVerdict_floorRuling
    (a1 a2 a3 a4 a5 a6 : SourceAnchor) (out : CharifBbcOutcome) :
    (out.toScopedVerdict a1 a2 a3 a4 a5 a6).floorRuling = out.floorRuling := by
  cases out with
  | sixtyFoldCookLchatchila b => cases b <;> rfl
  | sixtyFoldRemaLchatchila | sixtyFoldPermittedLchatchila | sixtyFoldPermittedBdieved
  | benYomoCooked | benYomoCold | einoBenYomo => rfl

/-- SA & Rema YD 96:3 — Exact split on *Eino Ben Yomo* non-knife utensil with *Davar Charif*. -/
theorem seif_96_3_eino_ben_yomo_split (k : FlavorKind) (hk : k ≠ .pareve) :
    (letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     Seif03.seif_96_3_charifInUtensil k false = .fullDegreeFromCharif k) ∧
    (letI : CharifRejuvenatesEinoBenYomoRule := ⟨false⟩
     Seif03.seif_96_3_charifInUtensil k false = .lifgamStale k) := by
  cases k with
  | pareve => exact False.elim (hk rfl)
  | meat | dairy | nonKosherIssur _ => exact ⟨rfl, rfl⟩

end HalachaLib.YorehDeah.Siman96
