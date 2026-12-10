import HalachaLib.Spec.YorehDeah.Siman96
import HalachaLib.Text.YorehDeah.Siman96

/-!
# `HalachaLib.Proofs.YorehDeah.Siman96` — Derivations & Soundness Proofs (SA & Rema YD 96:1–4)

Per-Siman constructive `Type`-valued derivations (`CharifBbcDeriv`), exact soundness theorem,
tier-ceiling invariants, and monotonicity proofs for SA & Rema YD 96:1–4 (*Davar Charif*).

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman96` and `HalachaLib.Text.YorehDeah.Siman96`
via a one-way import boundary.
-/

namespace HalachaLib.YorehDeah.Siman96

open HalachaLib

/-! ## 1. Constructive `Type`-Valued Derivation (`CharifBbcDeriv`) -/

/-- Constructive derivation for *Davar Charif* meat/dairy conflict (SA & Rema YD 96:1–4). -/
inductive CharifBbcDeriv (benYomo cookedWithCompanion : Bool) : CharifBbcOutcome → Type where
  | ben_yomo_cooked (hbyo : benYomo = true) (hcook : cookedWithCompanion = true) :
      CharifBbcDeriv benYomo cookedWithCompanion .benYomoCooked
  | ben_yomo_cold (hbyo : benYomo = true) (hcold : cookedWithCompanion = false) :
      CharifBbcDeriv benYomo cookedWithCompanion .benYomoCold
  | eino_ben_yomo (hbyo : benYomo = false) :
      CharifBbcDeriv benYomo cookedWithCompanion .einoBenYomo

def deriveCharifMeatDairyConflict (benYomo cookedWithCompanion : Bool) :
    Σ out : CharifBbcOutcome, CharifBbcDeriv benYomo cookedWithCompanion out :=
  match benYomo with
  | true =>
    match cookedWithCompanion with
    | true  => ⟨_, .ben_yomo_cooked rfl rfl⟩
    | false => ⟨_, .ben_yomo_cold rfl rfl⟩
  | false => ⟨_, .eino_ben_yomo rfl⟩

theorem deriveCharifMeatDairyConflict_eq_eval (benYomo cookedWithCompanion : Bool) :
    (deriveCharifMeatDairyConflict benYomo cookedWithCompanion).1 =
      Seif01_04.evalCharifMeatDairyConflictOutcome benYomo cookedWithCompanion := by
  cases benYomo <;> cases cookedWithCompanion <;> rfl

/-! ## 2. Safety, Tier-Ceiling & Monotonicity Invariants -/

/-- Any conflicting *Davar Charif* meat/dairy outcome is ALWAYS forbidden (`isPermitted = false`). -/
theorem charif_meat_dairy_always_assur (benYomo cookedWithCompanion : Bool) :
    (Seif01_04.evalCharifMeatDairyConflictOutcome benYomo cookedWithCompanion).floorRuling.isPermitted =
      false := by
  cases benYomo <;> cases cookedWithCompanion <;> rfl

/-- When NOT cooked together (`cookedWithCompanion = false`), *Davar Charif* meat/dairy conflict
is NEVER *D'Oraisa* (`ASSUR D'Rabbanan`). -/
theorem charif_cold_never_doraisa (benYomo : Bool) :
    (Seif01_04.evalCharifMeatDairyConflictOutcome benYomo false).floorRuling =
      .assur .derabanan := by
  cases benYomo <;> rfl

/-- *Davar Charif* cooked in a *Ben Yomo* pot and then cooked with the opposite type is *D'Oraisa*. -/
theorem charif_ben_yomo_cooked_is_doraisa :
    (Seif01_04.evalCharifMeatDairyConflictOutcome true true).floorRuling =
      .assur .doraisa := rfl

/-- *Davar Charif* rejuvenating an *Eino Ben Yomo* pot with opposite meat/dairy is *D'Rabbanan*. -/
theorem charif_eino_ben_yomo_is_derabanan (cookedWithCompanion : Bool) :
    (Seif01_04.evalCharifMeatDairyConflictOutcome false cookedWithCompanion).floorRuling =
      .assur .derabanan := by
  cases cookedWithCompanion <;> rfl

/-- Cooking with companion never weakens severity vs. eating cold. -/
theorem charif_cooking_never_weakens_ruling (benYomo : Bool) :
    (Seif01_04.evalCharifMeatDairyConflictOutcome benYomo false).floorRuling.severity ≤
    (Seif01_04.evalCharifMeatDairyConflictOutcome benYomo true).floorRuling.severity := by
  cases benYomo <;> decide

/-- A *Ben Yomo* utensil never yields a weaker *Charif* ruling than an *Eino Ben Yomo* utensil. -/
theorem charif_ben_yomo_never_weakens_ruling (cookedWithCompanion : Bool) :
    (Seif01_04.evalCharifMeatDairyConflictOutcome false cookedWithCompanion).floorRuling.severity ≤
    (Seif01_04.evalCharifMeatDairyConflictOutcome true cookedWithCompanion).floorRuling.severity := by
  cases cookedWithCompanion <;> decide

/-- `CharifBbcOutcome.toScopedVerdict` preserves `floorRuling` identically for any anchors. -/
theorem charifBbcOutcome_toScopedVerdict_floorRuling
    (cookedAnchor coldAnchor : SourceAnchor) (out : CharifBbcOutcome) :
    (out.toScopedVerdict cookedAnchor coldAnchor).floorRuling = out.floorRuling := by
  cases out <;> rfl

end HalachaLib.YorehDeah.Siman96
