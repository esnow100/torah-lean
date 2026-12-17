import HalachaLib.Spec.YorehDeah.Siman87
import HalachaLib.Text.YorehDeah.Siman87
import HalachaLib.Pipelines.BaselineKashrus

/-!
# `HalachaLib.Proofs.YorehDeah.Siman87` — Derivations, Execution Plumbing, Soundness Proofs & Receipts (YD 87:1–11)

All proof machinery, constructive `Type`-valued derivations (`MeatClassDeriv`, `MilkClassDeriv`,
`IntrinsicDeriv`, `Siman87Deriv`, `RennetDeriv`), multi-issur execution & trace-guided `DisputeTree`
plumbing (`Shita87.toValuation`, `askMilkShita`, `askUnlaidEggShita`, `evalBasarBeChalavVerdict`,
`evalFullPsak`, `evalFullPsakTree`, `evalResolution`), soundness/completeness theorems, *L'Kuli Alma*
universality proofs, anti-drift regressions, and 4-part `PsakReceipt` entrypoints for Siman 87.

Strictly separated from `HalachaLib.Spec.YorehDeah.Siman87` (pure halachic rules) and
`HalachaLib.Text.YorehDeah.Siman87` (display helpers, dispute labels, primary-source anchors, and scope cards).
-/

namespace HalachaLib.YorehDeah.Siman87

open HalachaLib
open HalachaLib.Pipelines.BaselineKashrus

namespace ShitaRambamRif
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule  := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule     := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule        := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule               := ⟨false⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule     := ⟨false⟩
scoped instance instMeorahBgidin   : UnlaidEggMeorahBgidinRule := ⟨false⟩
scoped instance instSoftShellEgg   : UnlaidEggSoftShellRule    := ⟨false⟩
scoped instance instNeveilahHanaah : NeveilahInMilkHanaahRule  := ⟨false⟩
def bundle : Shita87 := NamedPosek.rambamRif.shita87
end ShitaRambamRif

namespace ShitaTosafosRosh
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule  := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule     := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule        := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule               := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule     := ⟨true⟩
scoped instance instMeorahBgidin   : UnlaidEggMeorahBgidinRule := ⟨false⟩
scoped instance instSoftShellEgg   : UnlaidEggSoftShellRule    := ⟨false⟩
scoped instance instNeveilahHanaah : NeveilahInMilkHanaahRule  := ⟨true⟩
def bundle : Shita87 := NamedPosek.tosafosRosh.shita87
end ShitaTosafosRosh

namespace ShitaMechaber
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule  := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule     := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule        := ⟨true⟩
scoped instance instRawWhey        : RawWheyRule               := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule     := ⟨false⟩
scoped instance instMeorahBgidin   : UnlaidEggMeorahBgidinRule := ⟨false⟩
scoped instance instSoftShellEgg   : UnlaidEggSoftShellRule    := ⟨false⟩
scoped instance instNeveilahHanaah : NeveilahInMilkHanaahRule  := ⟨false⟩
def bundle : Shita87 := NamedPosek.mechaber.shita87
end ShitaMechaber

namespace ShitaRema
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule  := ⟨false⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule     := ⟨true⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule        := ⟨false⟩
scoped instance instRawWhey        : RawWheyRule               := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule     := ⟨true⟩
scoped instance instMeorahBgidin   : UnlaidEggMeorahBgidinRule := ⟨true⟩
scoped instance instSoftShellEgg   : UnlaidEggSoftShellRule    := ⟨true⟩
scoped instance instNeveilahHanaah : NeveilahInMilkHanaahRule  := ⟨true⟩
def bundle : Shita87 := NamedPosek.rema.shita87
end ShitaRema

namespace ShitaShach
scoped instance instMarisDerabanan : MarisAyinOnDerabananRule  := ⟨true⟩
scoped instance instMarisTemeah    : MarisAyinOnTemeahRule     := ⟨false⟩
scoped instance instMaleMilk       : MaleAnimalMilkRule        := ⟨false⟩
scoped instance instRawWhey        : RawWheyRule               := ⟨true⟩
scoped instance instStomachMilk    : LiquidStomachMilkRule     := ⟨true⟩
scoped instance instMeorahBgidin   : UnlaidEggMeorahBgidinRule := ⟨true⟩
scoped instance instSoftShellEgg   : UnlaidEggSoftShellRule    := ⟨true⟩
scoped instance instNeveilahHanaah : NeveilahInMilkHanaahRule  := ⟨true⟩
def bundle : Shita87 := NamedPosek.shach.shita87
end ShitaShach

/-! ## 1. Declarative Inductive Proof System + Soundness & Completeness Theorem -/

/-- Declarative halachic derivation relation (`Prop`) for Siman 87:1–9.
Each constructor corresponds directly to a substantive halachic rule in Shulchan Aruch
rather than a hardcoded lookup table. -/
inductive BasarBeChalavProhibits
    [neveilahHanaah : NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule]
    [UnlaidEggSoftShellRule]
    (mix : FoodMixture)
    (act : MixtureAction) : NormTier → Prop where
  | torah_fire_cooked :
      classifyMeat mix.meat mix.ctx = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = true →
      BasarBeChalavProhibits mix act .doraisa
  | rabbinic_non_fire_livestock :
      classifyMeat mix.meat mix.ctx = .torahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      isFireCookedAction act = false →
      (match act with | .cook _ | .eat _ => True | .benefit _ => False) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_milk_with_livestock :
      classifyMeat mix.meat mix.ctx = .torahLivestockFlesh →
      classifyMilk mix.liquid = .rabbinicMilk →
      (match act with | .cook _ | .eat _ => True | .benefit _ => False) →
      BasarBeChalavProhibits mix act .derabanan
  | rabbinic_chayah_milk_eat :
      classifyMeat mix.meat mix.ctx = .torahLivestockFlesh →
      classifyMilk mix.liquid = .chayahMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | neveilah_fire_cook :
      classifyMeat mix.meat mix.ctx = .neveilahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      act = .cook .fire →
      BasarBeChalavProhibits mix act .doraisa
  | neveilah_non_fire_cook :
      classifyMeat mix.meat mix.ctx = .neveilahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      (act = .cook .smoked ∨ act = .cook .hotSprings) →
      BasarBeChalavProhibits mix act .derabanan
  | neveilah_rabbinic_milk_cook :
      classifyMeat mix.meat mix.ctx = .neveilahLivestockFlesh →
      classifyMilk mix.liquid = .rabbinicMilk →
      (∃ cm, act = .cook cm) →
      BasarBeChalavProhibits mix act .derabanan
  | neveilah_fire_hanaah_assur :
      classifyMeat mix.meat mix.ctx = .neveilahLivestockFlesh →
      classifyMilk mix.liquid = .torahMilk →
      act = .benefit (.cooked .fire) →
      neveilahHanaah.forbidsHanaah = true →
      BasarBeChalavProhibits mix act .doraisa
  | rabbinic_meat_eat :
      classifyMeat mix.meat mix.ctx = .rabbinicMeat →
      classifyMilk mix.liquid ≠ .nonMilk →
      (∃ s, act = .eat s) →
      BasarBeChalavProhibits mix act .derabanan
  | maris_ayin_rule
      (resembled : Ruling) (hekerEff : Bool) (t : NormTier) :
      intrinsicBasarBeChalav mix act = .mutar →
      resembledTorahDish mix act = some (resembled, hekerEff) →
      applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .assur t →
      BasarBeChalavProhibits mix act t

/-- Helper: `intrinsicBasarBeChalav` is sound & complete with respect to the
non-*Mar'is Ayin* constructors of `BasarBeChalavProhibits`. -/
private theorem intrinsic_eq_assur_implies_prohibits
    [neveilahHanaah : NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule]
    [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier)
    (h : intrinsicBasarBeChalav mix act = .assur t) :
    BasarBeChalavProhibits mix act t := by
  unfold intrinsicBasarBeChalav Seif01.evalTorahLivestockAction Seif01.evalRabbinicMeatAction Seif03a.evalNeveilahAction at h
  cases hm : classifyMeat mix.meat mix.ctx <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at h
  · -- torahLivestockFlesh, torahMilk
    cases hf : isFireCookedAction act
    · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases act with
      | cook m => cases h; exact .rabbinic_non_fire_livestock hm hl hf trivial
      | eat s  => cases h; exact .rabbinic_non_fire_livestock hm hl hf trivial
      | benefit s => cases h
    · simp only [hf, ↓reduceIte] at h
      cases h
      exact .torah_fire_cooked hm hl hf
  · -- torahLivestockFlesh, rabbinicMilk
    cases act with
    | cook m => cases h; exact .rabbinic_milk_with_livestock hm hl trivial
    | eat s  => cases h; exact .rabbinic_milk_with_livestock hm hl trivial
    | benefit s => cases h
  · -- torahLivestockFlesh, chayahMilk
    cases act with
    | cook m => cases h
    | eat s  => cases h; exact .rabbinic_chayah_milk_eat hm hl ⟨s, rfl⟩
    | benefit s => cases h
  · cases h
  · -- neveilahLivestockFlesh, torahMilk
    cases act with
    | cook cm =>
      cases cm with
      | fire       => cases h; exact .neveilah_fire_cook hm hl rfl
      | smoked     => cases h; exact .neveilah_non_fire_cook hm hl (Or.inl rfl)
      | hotSprings => cases h; exact .neveilah_non_fire_cook hm hl (Or.inr rfl)
    | eat _ => cases h
    | benefit st =>
      cases st with
      | cold => cases h
      | cooked cm =>
        cases cm with
        | fire =>
          cases hnh : neveilahHanaah.forbidsHanaah
          · simp only [hnh, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hnh, ↓reduceIte] at h; cases h; exact .neveilah_fire_hanaah_assur hm hl rfl hnh
        | smoked | hotSprings => cases h
  · -- neveilahLivestockFlesh, rabbinicMilk
    cases act with
    | cook cm   => cases h; exact .neveilah_rabbinic_milk_cook hm hl ⟨cm, rfl⟩
    | eat _     => cases h
    | benefit _ => cases h
  · cases h
  · cases h
  · -- rabbinicMeat, torahMilk
    cases act with
    | cook m => cases h
    | eat s  => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · -- rabbinicMeat, rabbinicMilk
    cases act with
    | cook m => cases h
    | eat s  => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · -- rabbinicMeat, chayahMilk
    cases act with
    | cook m => cases h
    | eat s  => cases h; exact .rabbinic_meat_eat hm (by rw [hl]; decide) ⟨s, rfl⟩
    | benefit s => cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

/-- **Soundness & Completeness Theorem for Siman 87:**
The executable evaluator `evalBasarBeChalavRuling` forbids at tier `t`
**if and only if** there exists a valid halachic derivation `BasarBeChalavProhibits mix act t`!
Holds universally across EVERY `FoodMixture`, `MixtureAction`, and *machlokes* combination. -/
theorem evalBasarBeChalav_iff_prohibits
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule]
    [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule]
    [RawWheyRule]
    [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule]
    [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier) :
    evalBasarBeChalavRuling mix act = .assur t ↔ BasarBeChalavProhibits mix act t := by
  constructor
  · intro h_eval
    unfold evalBasarBeChalavRuling at h_eval
    cases hb : intrinsicBasarBeChalav mix act with
    | assur t' =>
      cases hr : resembledTorahDish mix act with
      | none =>
        simp only [hb, hr] at h_eval
        cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
      | some val =>
        rcases val with ⟨resembled, hekerEff⟩
        simp only [hb, hr, applyMarisAyin] at h_eval
        cases h_eval
        exact intrinsic_eq_assur_implies_prohibits mix act t hb
    | mutar =>
      cases hr : resembledTorahDish mix act with
      | none =>
        simp only [hb, hr] at h_eval
        cases h_eval
      | some val =>
        rcases val with ⟨resembled, hekerEff⟩
        simp only [hb, hr] at h_eval
        exact .maris_ayin_rule resembled hekerEff t hb hr h_eval
  · intro h_deriv
    unfold evalBasarBeChalavRuling
    cases h_deriv with
    | torah_fire_cooked hm hl hf =>
      have hb : intrinsicBasarBeChalav mix act = .assur .doraisa := by
        simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl, hf]
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | rabbinic_non_fire_livestock hm hl hf hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl, hf]
        | eat _  => simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl, hf]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | rabbinic_milk_with_livestock hm hl hnotben =>
      have hb : intrinsicBasarBeChalav mix act = .assur .derabanan := by
        cases act with
        | cook _ => simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl]
        | eat _  => simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl]
        | benefit _ => exact False.elim hnotben
      cases hr : resembledTorahDish mix act with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | rabbinic_chayah_milk_eat hm hl heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        simp [intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | neveilah_fire_cook hm hl hact =>
      subst hact
      have hb : intrinsicBasarBeChalav mix (.cook .fire) = .assur .doraisa := by
        simp [intrinsicBasarBeChalav, Seif03a.evalNeveilahAction, hm, hl]
      cases hr : resembledTorahDish mix (.cook .fire) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | neveilah_non_fire_cook hm hl hact =>
      rcases hact with rfl | rfl
      · have hb : intrinsicBasarBeChalav mix (.cook .smoked) = .assur .derabanan := by
          simp [intrinsicBasarBeChalav, Seif03a.evalNeveilahAction, hm, hl]
        cases hr : resembledTorahDish mix (.cook .smoked) with
        | none => simp [hb]
        | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
      · have hb : intrinsicBasarBeChalav mix (.cook .hotSprings) = .assur .derabanan := by
          simp [intrinsicBasarBeChalav, Seif03a.evalNeveilahAction, hm, hl]
        cases hr : resembledTorahDish mix (.cook .hotSprings) with
        | none => simp [hb]
        | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | neveilah_rabbinic_milk_cook hm hl hcook =>
      rcases hcook with ⟨cm, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.cook cm) = .assur .derabanan := by
        simp [intrinsicBasarBeChalav, Seif03a.evalNeveilahAction, hm, hl]
      cases hr : resembledTorahDish mix (.cook cm) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | neveilah_fire_hanaah_assur hm hl hact hnh =>
      subst hact
      have hb : intrinsicBasarBeChalav mix (.benefit (.cooked .fire)) = .assur .doraisa := by
        simp [intrinsicBasarBeChalav, Seif03a.evalNeveilahAction, hm, hl, hnh]
      cases hr : resembledTorahDish mix (.benefit (.cooked .fire)) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | rabbinic_meat_eat hm hlne heat =>
      rcases heat with ⟨s, rfl⟩
      have hb : intrinsicBasarBeChalav mix (.eat s) = .assur .derabanan := by
        cases hl : classifyMilk mix.liquid with
        | nonMilk => exact False.elim (hlne hl)
        | torahMilk    => simp [intrinsicBasarBeChalav, Seif01.evalRabbinicMeatAction, hm, hl]
        | rabbinicMilk => simp [intrinsicBasarBeChalav, Seif01.evalRabbinicMeatAction, hm, hl]
        | chayahMilk   => simp [intrinsicBasarBeChalav, Seif01.evalRabbinicMeatAction, hm, hl]
      cases hr : resembledTorahDish mix (.eat s) with
      | none => simp [hb]
      | some val => rcases val with ⟨r, he⟩; simp [hb, applyMarisAyin]
    | maris_ayin_rule resembled hekerEff t' hb hr hma =>
      simp [hb, hr, hma]

/-! ## 2. Proof-Carrying Constructive Derivations (`Type`) & Anti-Drift Theorems -/

/-! ### 2.1 Constructive Classification Derivations (`MeatClassDeriv` & `MilkClassDeriv`) -/

/-- Constructive `Type`-valued derivation of `classifyMeat m ctx`, capturing the exact
SA YD 87:5 vs. Shach (s.k. 10) & Taz/Maharshal (s.k. 6) unlaid-egg *machlokos*. -/
inductive MeatClassDeriv
    [meorah : UnlaidEggMeorahBgidinRule]
    [soft : UnlaidEggSoftShellRule]
    (m : MeatPortion) (ctx : RulingContext) : MeatBasarClass → Type where
  | livestock_flesh (s : KosherLivestock) (h : m = .behemahTehorah s .flesh .kosher) :
      MeatClassDeriv m ctx .torahLivestockFlesh
  | livestock_shalil (s : KosherLivestock) (h : m = .behemahTehorah s .shalilFetus .kosher) :
      MeatClassDeriv m ctx .torahLivestockFlesh
  | neveilah_livestock_flesh (s : KosherLivestock) (sh : ShechitaStatus)
      (h : m = .behemahTehorah s .flesh sh) (h_sh : sh = .neveilah ∨ sh = .treifah) :
      MeatClassDeriv m ctx .neveilahLivestockFlesh
  | neveilah_livestock_shalil (s : KosherLivestock) (sh : ShechitaStatus)
      (h : m = .behemahTehorah s .shalilFetus sh) (h_sh : sh = .neveilah ∨ sh = .treifah) :
      MeatClassDeriv m ctx .neveilahLivestockFlesh
  | livestock_non_flesh (s : KosherLivestock) (sh : ShechitaStatus)
      (h : m = .behemahTehorah s .nonFleshStructural sh) :
      MeatClassDeriv m ctx .rabbinicMeat
  | chayah_flesh (sh : ShechitaStatus) (h : m = .chayahTehorah .flesh sh) :
      MeatClassDeriv m ctx .rabbinicMeat
  | chayah_shalil (sh : ShechitaStatus) (h : m = .chayahTehorah .shalilFetus sh) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_flesh (sh : ShechitaStatus) (h : m = .ofTahor .flesh sh) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_unfinished_egg (sh : ShechitaStatus) (h : m = .ofTahor .eggUnfinishedYolkOnly sh) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_unlaid_yolk_only (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh) (h_no_white : st.hasWhite = false) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_unlaid_meorah_bgidin_shach_taz (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_gidin : st.attachedToGidin = true)
      (h_shita : meorah.forbidsMeorahBgidin = true) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_unlaid_meorah_bgidin_mechaber (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_gidin : st.attachedToGidin = true)
      (h_shita : meorah.forbidsMeorahBgidin = false) :
      MeatClassDeriv m ctx .excluded
  | of_unlaid_hard_shell_detached (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_detach : st.attachedToGidin = false)
      (h_hard : st.hasHardShell = true) :
      MeatClassDeriv m ctx .excluded
  | of_unlaid_soft_shell_shach_lchatchila (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_detach : st.attachedToGidin = false)
      (h_soft : st.hasHardShell = false)
      (h_ctx : ctx = .lchatchila) (h_shita : soft.strictLchatchila = true) :
      MeatClassDeriv m ctx .rabbinicMeat
  | of_unlaid_soft_shell_mechaber_lchatchila (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_detach : st.attachedToGidin = false)
      (h_soft : st.hasHardShell = false)
      (h_ctx : ctx = .lchatchila) (h_shita : soft.strictLchatchila = false) :
      MeatClassDeriv m ctx .excluded
  | of_unlaid_soft_shell_bdieved (st : UnlaidEggState) (sh : ShechitaStatus)
      (h : m = .ofTahor (.eggUnlaid st) sh)
      (h_white : st.hasWhite = true) (h_detach : st.attachedToGidin = false)
      (h_soft : st.hasHardShell = false) (h_ctx : ctx = .bdieved) :
      MeatClassDeriv m ctx .excluded
  | blood_excluded
      (h : (∃ s sh, m = .behemahTehorah s .blood sh) ∨
           (∃ sh, m = .chayahTehorah .blood sh) ∨
           (∃ sh, m = .ofTahor .blood sh)) :
      MeatClassDeriv m ctx .excluded
  | finished_egg_excluded (sh : ShechitaStatus) (h : m = .ofTahor .eggFinished sh) :
      MeatClassDeriv m ctx .excluded
  | excluded_species
      (h : (∃ p, m = .behemahTemeah p) ∨ (∃ p, m = .dagTahor p) ∨
           (∃ p, m = .chagavTahor p) ∨ (∃ p, m = .human p)) :
      MeatClassDeriv m ctx .excluded
  | non_applicable_part (h : classifyMeat m ctx = .excluded) :
      MeatClassDeriv m ctx .excluded

def MeatClassDeriv.toDerivationNode
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {m : MeatPortion} {ctx : RulingContext} {c : MeatBasarClass} :
    MeatClassDeriv m ctx c → DerivationNode
  | .livestock_flesh _ _ =>
    .node "YD87.meat.livestock_flesh" "Meat classified as Torah livestock flesh"
      Seif02.anchorLivestock [("meat", m.pretty)] [] []
  | .livestock_shalil _ _ =>
    .node "YD87.meat.shalil" "Shalil fetus classified as Torah livestock flesh"
      Seif07.anchorShalil [("meat", m.pretty)] [] []
  | .neveilah_livestock_flesh _ _ _ _ =>
    .node "YD87.meat.neveilah_livestock_flesh" "Neveilah/treifah kosher livestock flesh classified as neveilah livestock (Torah bishul; eating via Siman 79; hana'ah machlokes)"
      Seif03a.anchorNeveilahCookTorah [("meat", m.pretty)] [] []
  | .neveilah_livestock_shalil _ _ _ _ =>
    .node "YD87.meat.neveilah_shalil" "Neveilah/treifah kosher livestock shalil fetus classified as neveilah livestock (Torah bishul; eating via Siman 79; hana'ah machlokes)"
      Seif03a.anchorNeveilahCookTorah [("meat", m.pretty)] [] []
  | .livestock_non_flesh _ _ _ =>
    .node "YD87.meat.livestock_non_flesh" "Livestock non-flesh part classified as Rabbinic meat"
      Seif07.anchorNonFlesh [("meat", m.pretty)] [] []
  | .chayah_flesh _ _ =>
    .node "YD87.meat.chayah_flesh" "Kosher wild game (chayah) flesh classified as Rabbinic meat"
      Seif03a.anchorChayahOf [("meat", m.pretty)] [] []
  | .chayah_shalil _ _ =>
    .node "YD87.meat.chayah_shalil" "Kosher wild game (chayah) fetus classified as Rabbinic meat"
      Seif03a.anchorChayahOf [("meat", m.pretty)] [] []
  | .of_flesh _ _ =>
    .node "YD87.meat.of_flesh" "Kosher poultry (of) flesh classified as Rabbinic meat"
      Seif03a.anchorChayahOf [("meat", m.pretty)] [] []
  | .of_unfinished_egg _ _ =>
    .node "YD87.meat.of_unfinished_egg" "Unfinished yolk-only egg classified as Rabbinic meat"
      Seif05.anchorUnfinishedEgg [("meat", m.pretty)] [] []
  | .of_unlaid_yolk_only st _ _ _ =>
    .node "YD87.meat.of_unlaid_yolk_only" "Unlaid egg with yolk only (no white) classified as Rabbinic meat (L'Kuli Alma)"
      Seif05.anchorUnfinishedEgg
      [("meat", m.pretty), ("hasWhite", "false"), ("attachedToGidin", toString st.attachedToGidin)] [] []
  | .of_unlaid_meorah_bgidin_shach_taz st _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_meorah_bgidin_shach_taz"
      "Unlaid egg attached to hen's sinews (me'orah b'gidin) classified as Rabbinic meat (Shach s.k. 10 & Taz/Maharshal s.k. 6)"
      Seif05.anchorMeorahBgidinShachTaz
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", toString st.hasHardShell), ("attachedToGidin", "true")]
      [⟨disputeUnlaidEggMeorahBgidin, true⟩] []
  | .of_unlaid_meorah_bgidin_mechaber st _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_meorah_bgidin_mechaber"
      "Complete unlaid egg (white + yolk) even while attached to sinews (me'orah b'gidin) classified as pareve / excluded (Mechaber SA YD 87:5)"
      Seif05.anchorMeorahBgidinMechaber
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", toString st.hasHardShell), ("attachedToGidin", "true")]
      [⟨disputeUnlaidEggMeorahBgidin, false⟩] []
  | .of_unlaid_hard_shell_detached _ _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_hard_shell_detached"
      "Detached unlaid egg with white + yolk + hard shell is pareve -> excluded from Basar B'Chalav (L'Kuli Alma)"
      Seif05.anchorFinishedEgg
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", "true"), ("attachedToGidin", "false")]
      [] []
  | .of_unlaid_soft_shell_shach_lchatchila _ _ _ _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_soft_shell_shach_lchatchila"
      "Detached soft-shelled unlaid egg (no hard shell) l'chatchila classified as Rabbinic meat (Shach YD 87:5 s.k. 10)"
      Seif05.anchorSoftShellShachLchatchila
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", "false"), ("attachedToGidin", "false"), ("context", "lchatchila")]
      [⟨disputeUnlaidEggSoftShell, true⟩] []
  | .of_unlaid_soft_shell_mechaber_lchatchila _ _ _ _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_soft_shell_mechaber_lchatchila"
      "Detached soft-shelled unlaid egg (white + yolk) l'chatchila classified as pareve / excluded (Mechaber SA YD 87:5)"
      Seif05.anchorSoftShellMechaber
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", "false"), ("attachedToGidin", "false"), ("context", "lchatchila")]
      [⟨disputeUnlaidEggSoftShell, false⟩] []
  | .of_unlaid_soft_shell_bdieved _ _ _ _ _ _ _ =>
    .node "YD87.meat.of_unlaid_soft_shell_bdieved"
      "Detached soft-shelled unlaid egg b'dieved classified as pareve / excluded (L'Kuli Alma per SA & Shach YD 87:5)"
      Seif05.anchorSoftShellBdieved
      [("meat", m.pretty), ("hasWhite", "true"), ("hasHardShell", "false"), ("attachedToGidin", "false"), ("context", "bdieved")]
      [] []
  | .blood_excluded _ =>
    .node "YD87.meat.blood_excluded" "Blood excluded from Basar B'Chalav (evaluated under Dam YD 66)"
      Seif06a.anchorBloodExcluded [("meat", m.pretty)] [] []
  | .finished_egg_excluded _ _ =>
    .node "YD87.meat.finished_egg_excluded" "Fully formed egg is pareve -> excluded from Basar B'Chalav"
      Seif05.anchorFinishedEgg [("meat", m.pretty)] [] []
  | .excluded_species _ =>
    .node "YD87.meat.excluded_species" "Species excluded from intrinsic Basar B'Chalav (Ma'achalos Asuros checked separately)"
      Seif03a.anchorExcluded [("meat", m.pretty)] [] []
  | .non_applicable_part _ =>
    .node "YD87.meat.non_applicable_part" "Anatomical part excluded from Basar B'Chalav for this species"
      Seif07.anchorNonFlesh [("meat", m.pretty)] [] []

/-- Exhaustive constructive deriver for `classifyMeat` (zero wildcards on species-typed `MeatPortion`). -/
def deriveMeatClass
    [meorah : UnlaidEggMeorahBgidinRule]
    [soft : UnlaidEggSoftShellRule]
    (m : MeatPortion) (ctx : RulingContext := .lchatchila) :
    Σ c : MeatBasarClass, MeatClassDeriv m ctx c :=
  match m with
  | .behemahTehorah s .flesh .kosher               => ⟨.torahLivestockFlesh, .livestock_flesh s rfl⟩
  | .behemahTehorah s .flesh .neveilah             => ⟨.neveilahLivestockFlesh, .neveilah_livestock_flesh s .neveilah rfl (Or.inl rfl)⟩
  | .behemahTehorah s .flesh .treifah              => ⟨.neveilahLivestockFlesh, .neveilah_livestock_flesh s .treifah rfl (Or.inr rfl)⟩
  | .behemahTehorah s .shalilFetus .kosher         => ⟨.torahLivestockFlesh, .livestock_shalil s rfl⟩
  | .behemahTehorah s .shalilFetus .neveilah       => ⟨.neveilahLivestockFlesh, .neveilah_livestock_shalil s .neveilah rfl (Or.inl rfl)⟩
  | .behemahTehorah s .shalilFetus .treifah        => ⟨.neveilahLivestockFlesh, .neveilah_livestock_shalil s .treifah rfl (Or.inr rfl)⟩
  | .behemahTehorah s .nonFleshStructural sh       => ⟨.rabbinicMeat, .livestock_non_flesh s sh rfl⟩
  | .behemahTehorah s .blood sh                    => ⟨.excluded, .blood_excluded (Or.inl ⟨s, sh, rfl⟩)⟩
  | .chayahTehorah .flesh sh                       => ⟨.rabbinicMeat, .chayah_flesh sh rfl⟩
  | .chayahTehorah .shalilFetus sh                 => ⟨.rabbinicMeat, .chayah_shalil sh rfl⟩
  | .chayahTehorah .nonFleshStructural _           => ⟨.excluded, .non_applicable_part rfl⟩
  | .chayahTehorah .blood sh                       => ⟨.excluded, .blood_excluded (Or.inr (Or.inl ⟨sh, rfl⟩))⟩
  | .ofTahor .flesh sh                             => ⟨.rabbinicMeat, .of_flesh sh rfl⟩
  | .ofTahor .eggUnfinishedYolkOnly sh             => ⟨.rabbinicMeat, .of_unfinished_egg sh rfl⟩
  | .ofTahor (.eggUnlaid st) sh =>
    match hw : st.hasWhite with
    | false => ⟨.rabbinicMeat, .of_unlaid_yolk_only st sh rfl hw⟩
    | true =>
      match hg : st.attachedToGidin with
      | true =>
        match hm : meorah.forbidsMeorahBgidin with
        | true  => ⟨.rabbinicMeat, .of_unlaid_meorah_bgidin_shach_taz st sh rfl hw hg hm⟩
        | false => ⟨.excluded, .of_unlaid_meorah_bgidin_mechaber st sh rfl hw hg hm⟩
      | false =>
        match hh : st.hasHardShell with
        | true => ⟨.excluded, .of_unlaid_hard_shell_detached st sh rfl hw hg hh⟩
        | false =>
          match ctx with
          | .bdieved => ⟨.excluded, .of_unlaid_soft_shell_bdieved st sh rfl hw hg hh rfl⟩
          | .lchatchila =>
            match hs : soft.strictLchatchila with
            | true  => ⟨.rabbinicMeat, .of_unlaid_soft_shell_shach_lchatchila st sh rfl hw hg hh rfl hs⟩
            | false => ⟨.excluded, .of_unlaid_soft_shell_mechaber_lchatchila st sh rfl hw hg hh rfl hs⟩
  | .ofTahor .eggFinished sh                       => ⟨.excluded, .finished_egg_excluded sh rfl⟩
  | .ofTahor .blood sh                             => ⟨.excluded, .blood_excluded (Or.inr (Or.inr ⟨sh, rfl⟩))⟩
  | .behemahTemeah p                               => ⟨.excluded, .excluded_species (Or.inl ⟨p, rfl⟩)⟩
  | .dagTahor p                                    => ⟨.excluded, .excluded_species (Or.inr (Or.inl ⟨p, rfl⟩))⟩
  | .chagavTahor p                                 => ⟨.excluded, .excluded_species (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩)))⟩
  | .human p                                       => ⟨.excluded, .excluded_species (Or.inr (Or.inr (Or.inr ⟨p, rfl⟩)))⟩

theorem deriveMeatClass_eq_classifyMeat
    [meorah : UnlaidEggMeorahBgidinRule] [soft : UnlaidEggSoftShellRule]
    (m : MeatPortion) (ctx : RulingContext) :
    (deriveMeatClass m ctx).1 = classifyMeat m ctx := by
  cases m with
  | ofTahor p sh =>
    cases p with
    | eggUnlaid st =>
      rcases st with ⟨hw, hh, hg⟩
      rcases meorah with ⟨bm⟩
      rcases soft with ⟨bs⟩
      cases hw <;> cases hh <;> cases hg <;> cases ctx <;> cases bm <;> cases bs <;> rfl
    | flesh | blood | eggFinished | eggUnfinishedYolkOnly => rfl
  | behemahTehorah _ p sh =>
    cases p <;> cases sh <;> rfl
  | chayahTehorah p _ =>
    cases p <;> rfl
  | behemahTemeah _ | dagTahor _ | chagavTahor _ | human _ => rfl

/-- Constructive `Type`-valued derivation of `classifyMilk liq`, recording the exact
*machlokes* `DisputeSide` whenever a shita axis is consulted. -/
inductive MilkClassDeriv
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) : MilkTier → Type where
  | live_livestock (s : KosherLivestock) (sh : ShechitaStatus) (isMom : Bool)
      (h : liq = .liveAnimalMilk (.behemahTehorah s sh) isMom) :
      MilkClassDeriv liq .torahMilk
  | live_chayah (sh : ShechitaStatus) (isMom : Bool)
      (h : liq = .liveAnimalMilk (.chayahTehorah sh) isMom) :
      MilkClassDeriv liq .chayahMilk
  | raw_whey_torah (h : liq = .rawWheyNesiuvai) (h_shita : whey.isDoraisa = true) :
      MilkClassDeriv liq .torahMilk
  | raw_whey_rabbinic (h : liq = .rawWheyNesiuvai) (h_shita : whey.isDoraisa = false) :
      MilkClassDeriv liq .rabbinicMilk
  | dead_livestock (s : KosherLivestock) (sh : ShechitaStatus)
      (h : liq = .deadAnimalMilk (.behemahTehorah s sh)) :
      MilkClassDeriv liq .rabbinicMilk
  | boiled_whey (h : liq = .boiledClearWheyWater) :
      MilkClassDeriv liq .rabbinicMilk
  | male_livestock_rabbinic (s : KosherLivestock) (sh : ShechitaStatus)
      (h : liq = .maleAnimalMilk (.behemahTehorah s sh))
      (h_shita : male.isRabbinicMilk = true) :
      MilkClassDeriv liq .rabbinicMilk
  | male_livestock_non_milk (s : KosherLivestock) (sh : ShechitaStatus)
      (h : liq = .maleAnimalMilk (.behemahTehorah s sh))
      (h_shita : male.isRabbinicMilk = false) :
      MilkClassDeriv liq .nonMilk
  | stomach_tzalul_rabbinic (h : liq = .stomachMilkTzalul) (h_shita : stom.forbidsLiquidStomachMilk = true) :
      MilkClassDeriv liq .rabbinicMilk
  | stomach_tzalul_non_milk (h : liq = .stomachMilkTzalul) (h_shita : stom.forbidsLiquidStomachMilk = false) :
      MilkClassDeriv liq .nonMilk
  | stomach_karush (h : liq = .stomachMilkKarush) :
      MilkClassDeriv liq .nonMilk
  | pareve_substitute (h : liq = .pareveSubstitute) :
      MilkClassDeriv liq .nonMilk
  | excluded_source_non_milk (h : classifyMilk liq = .nonMilk) :
      MilkClassDeriv liq .nonMilk

def MilkClassDeriv.toDerivationNode
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    {liq : MilkSubstance} {t : MilkTier} :
    MilkClassDeriv liq t → DerivationNode
  | .live_livestock _ _ _ _ =>
    .node "YD87.milk.live_livestock" "Live kosher livestock milk classified as Torah-tier milk"
      Seif02.anchorLivestock [("liquid", liq.pretty)] [] []
  | .live_chayah _ _ _ =>
    .node "YD87.milk.live_chayah" "Kosher wild game (chayah) milk classified as chayah milk (Rabbinic eating only)"
      Seif03a.anchorChayahMilk [("liquid", liq.pretty)] [] []
  | .raw_whey_torah _ _ =>
    .node "YD87.milk.raw_whey_torah" "Raw whey classified as Torah-tier milk"
      Seif08.anchorRawWheyDoraisa [("liquid", liq.pretty)]
      [⟨disputeRawWhey, true⟩] []
  | .raw_whey_rabbinic _ _ =>
    .node "YD87.milk.raw_whey_rabbinic" "Raw whey classified as Rabbinic-tier milk"
      Seif08.anchorRawWheyDerabanan [("liquid", liq.pretty)]
      [⟨disputeRawWhey, false⟩] []
  | .dead_livestock _ _ _ =>
    .node "YD87.milk.dead_livestock" "Post-mortem livestock milk classified as Rabbinic milk"
      Seif06a.anchorDeadMilk [("liquid", liq.pretty)] [] []
  | .boiled_whey _ =>
    .node "YD87.milk.boiled_whey" "Twice-boiled clear whey water classified as Rabbinic milk"
      Seif08.anchorBoiledWhey [("liquid", liq.pretty)] [] []
  | .male_livestock_rabbinic _ _ _ _ =>
    .node "YD87.milk.male_livestock_rabbinic" "Male animal milk classified as Rabbinic milk (patur aval assur)"
      Seif06a.anchorMaleMechaber [("liquid", liq.pretty)]
      [⟨disputeMaleAnimalMilk, true⟩] []
  | .male_livestock_non_milk _ _ _ _ =>
    .node "YD87.milk.male_livestock_non_milk" "Male animal milk classified as non-milk (mutar even to eat)"
      Seif06a.anchorMaleRema [("liquid", liq.pretty)]
      [⟨disputeMaleAnimalMilk, false⟩] []
  | .stomach_tzalul_rabbinic _ _ =>
    .node "YD87.milk.stomach_tzalul_rabbinic" "Clear liquid stomach milk classified as Rabbinic milk"
      Seif09.anchorTzalulRema [("liquid", liq.pretty)]
      [⟨disputeLiquidStomachMilk, true⟩] []
  | .stomach_tzalul_non_milk _ _ =>
    .node "YD87.milk.stomach_tzalul_non_milk" "Clear liquid stomach milk classified as non-milk"
      Seif09.anchorTzalulMechaber [("liquid", liq.pretty)]
      [⟨disputeLiquidStomachMilk, false⟩] []
  | .stomach_karush _ =>
    .node "YD87.milk.stomach_karush" "Curdled stomach milk (karush) is pirsha -> non-milk"
      Seif09.anchorKarush [("liquid", liq.pretty)] [] []
  | .pareve_substitute _ =>
    .node "YD87.milk.pareve_substitute" "Pareve milk substitute classified as non-milk"
      Seif03b.anchorPareveSub [("liquid", liq.pretty)] [] []
  | .excluded_source_non_milk _ =>
    .node "YD87.milk.excluded_source_non_milk" "Liquid source excluded from halachic Basar B'Chalav milk"
      Seif03a.anchorExcluded [("liquid", liq.pretty)] [] []

/-- Exhaustive constructive deriver for `classifyMilk` (zero wildcards on mammal-typed `MilkSubstance`). -/
def deriveMilkClass
    [male : MaleAnimalMilkRule]
    [whey : RawWheyRule]
    [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) : Σ t : MilkTier, MilkClassDeriv liq t :=
  match liq with
  | .liveAnimalMilk (.behemahTehorah s sh) isMom => ⟨.torahMilk, .live_livestock s sh isMom rfl⟩
  | .liveAnimalMilk (.chayahTehorah sh) isMom    => ⟨.chayahMilk, .live_chayah sh isMom rfl⟩
  | .liveAnimalMilk .behemahTemeah _             => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .liveAnimalMilk .human _                     => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .rawWheyNesiuvai =>
    match h : whey.isDoraisa with
    | true  => ⟨.torahMilk, .raw_whey_torah rfl h⟩
    | false => ⟨.rabbinicMilk, .raw_whey_rabbinic rfl h⟩
  | .deadAnimalMilk (.behemahTehorah s sh)       => ⟨.rabbinicMilk, .dead_livestock s sh rfl⟩
  | .deadAnimalMilk (.chayahTehorah _)           => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .behemahTemeah               => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .deadAnimalMilk .human                       => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .boiledClearWheyWater                        => ⟨.rabbinicMilk, .boiled_whey rfl⟩
  | .maleAnimalMilk (.behemahTehorah s sh) =>
    match h : male.isRabbinicMilk with
    | true  => ⟨.rabbinicMilk, .male_livestock_rabbinic s sh rfl h⟩
    | false => ⟨.nonMilk, .male_livestock_non_milk s sh rfl h⟩
  | .maleAnimalMilk (.chayahTehorah _)           => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .behemahTemeah               => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .maleAnimalMilk .human                       => ⟨.nonMilk, .excluded_source_non_milk rfl⟩
  | .stomachMilkTzalul =>
    match h : stom.forbidsLiquidStomachMilk with
    | true  => ⟨.rabbinicMilk, .stomach_tzalul_rabbinic rfl h⟩
    | false => ⟨.nonMilk, .stomach_tzalul_non_milk rfl h⟩
  | .stomachMilkKarush                           => ⟨.nonMilk, .stomach_karush rfl⟩
  | .pareveSubstitute                            => ⟨.nonMilk, .pareve_substitute rfl⟩

theorem deriveMilkClass_eq_classifyMilk
    [male : MaleAnimalMilkRule] [whey : RawWheyRule] [stom : LiquidStomachMilkRule]
    (liq : MilkSubstance) :
    (deriveMilkClass liq).1 = classifyMilk liq := by
  cases liq with
  | liveAnimalMilk src _ | deadAnimalMilk src => cases src <;> rfl
  | maleAnimalMilk src =>
    cases src with
    | behemahTehorah _ _ => rcases male with ⟨b⟩; cases b <;> rfl
    | chayahTehorah _ | behemahTemeah | human => rfl
  | rawWheyNesiuvai   => rcases whey with ⟨b⟩; cases b <;> rfl
  | stomachMilkTzalul => rcases stom with ⟨b⟩; cases b <;> rfl
  | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute => rfl

/-! ### 2.2 Constructive Intrinsic & Full Siman 87 Derivations (`IntrinsicDeriv` & `Siman87Deriv`) -/

/-- Exhaustive non-benefit predicate on `MixtureAction` (zero wildcards). -/
def isCookOrEat : MixtureAction → Prop
  | .cook _    => True
  | .eat _     => True
  | .benefit _ => False

/-- Exhaustive anchor selector for non-fire/cold livestock + Torah milk (zero wildcards). -/
private def nonFireActionAnchor : MixtureAction → SourceAnchor
  | .eat .cold         => Seif01.anchorCold
  | .eat (.cooked _)   => Seif06b.anchorNonFire
  | .cook _            => Seif06b.anchorNonFire
  | .benefit _         => Seif01.anchorHanaah

/-- Specific primary anchor for `torah_fire_cooked`, preserving Se'if 87:8 (`rawWheyNesiuvai`)
and Se'if 87:7 (`shalilFetus`) specificity over the general 87:1–2 anchor. -/
private def torahFireAnchor
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {m : MeatPortion} {ctx : RulingContext} {l : MilkSubstance}
    (dm : MeatClassDeriv m ctx .torahLivestockFlesh)
    (dl : MilkClassDeriv l .torahMilk) : SourceAnchor :=
  match dl with
  | .raw_whey_torah _ _ => Seif08.anchorRawWheyDoraisa
  | .live_livestock _ _ _ _ =>
    match dm with
    | .livestock_shalil _ _ => Seif07.anchorShalil
    | .livestock_flesh _ _  => Seif01.anchorTorah

private theorem torahFireAnchor_eq
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {m : MeatPortion} {ctx : RulingContext} {l : MilkSubstance}
    (dm : MeatClassDeriv m ctx .torahLivestockFlesh)
    (dl : MilkClassDeriv l .torahMilk) :
    torahFireAnchor dm dl =
      if dl.toDerivationNode.anchor == Seif08.anchorRawWheyDoraisa then Seif08.anchorRawWheyDoraisa
      else if dm.toDerivationNode.anchor == Seif07.anchorShalil then Seif07.anchorShalil
      else Seif01.anchorTorah := by
  cases dl <;> cases dm <;> rfl

/-- Constructive `Type`-valued derivation of `intrinsicBasarBeChalav mix act`.
Every `ASSUR` AND every `MUTAR` path has its own proof-checked constructor,
making citation drift structurally impossible! -/
inductive IntrinsicDeriv
    [neveilahHanaah : NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : Ruling → Type where
  | torah_fire_cooked
      (dm : MeatClassDeriv mix.meat mix.ctx .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_fire : isFireCookedAction act = true) :
      IntrinsicDeriv mix act (.assur .doraisa)
  | rabbinic_non_fire_livestock
      (dm : MeatClassDeriv mix.meat mix.ctx .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_not_fire : isFireCookedAction act = false)
      (h_not_ben : isCookOrEat act) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | rabbinic_milk_with_livestock
      (dm : MeatClassDeriv mix.meat mix.ctx .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .rabbinicMilk)
      (h_not_ben : isCookOrEat act) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | rabbinic_chayah_milk_eat
      (dm : MeatClassDeriv mix.meat mix.ctx .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .chayahMilk)
      (st : MixtureState) (h_act : act = .eat st) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | neveilah_fire_cook
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_act : act = .cook .fire) :
      IntrinsicDeriv mix act (.assur .doraisa)
  | neveilah_non_fire_cook
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_act : act = .cook .smoked ∨ act = .cook .hotSprings) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | neveilah_rabbinic_milk_cook
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .rabbinicMilk)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | neveilah_fire_hanaah_assur
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_act : act = .benefit (.cooked .fire))
      (h_shita : neveilahHanaah.forbidsHanaah = true) :
      IntrinsicDeriv mix act (.assur .doraisa)
  | neveilah_fire_hanaah_mutar
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .torahMilk)
      (h_act : act = .benefit (.cooked .fire))
      (h_shita : neveilahHanaah.forbidsHanaah = false) :
      IntrinsicDeriv mix act .mutar
  | neveilah_eat_ein_issur
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (h_milk : ml ≠ .nonMilk)
      (st : MixtureState) (h_act : act = .eat st) :
      IntrinsicDeriv mix act .mutar
  | neveilah_cook_chayah_milk
      (dm : MeatClassDeriv mix.meat mix.ctx .neveilahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .chayahMilk)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act .mutar
  | rabbinic_meat_eat
      (dm : MeatClassDeriv mix.meat mix.ctx .rabbinicMeat)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (h_milk : ml ≠ .nonMilk)
      (st : MixtureState) (h_act : act = .eat st) :
      IntrinsicDeriv mix act (.assur .derabanan)
  | excluded_meat
      (dm : MeatClassDeriv mix.meat mix.ctx .excluded)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml) :
      IntrinsicDeriv mix act .mutar
  | non_milk
      (mc : MeatBasarClass) (dm : MeatClassDeriv mix.meat mix.ctx mc)
      (dl : MilkClassDeriv mix.liquid .nonMilk) :
      IntrinsicDeriv mix act .mutar
  | benefit_permitted_non_doraisa
      (mc : MeatBasarClass) (dm : MeatClassDeriv mix.meat mix.ctx mc)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (st : MixtureState) (h_act : act = .benefit st)
      (h_not_torah_fire : ¬ ((mc = .torahLivestockFlesh ∨ mc = .neveilahLivestockFlesh) ∧
                              ml = .torahMilk ∧ isFireCookedAction act = true)) :
      IntrinsicDeriv mix act .mutar
  | cook_permitted_rabbinic_meat
      (dm : MeatClassDeriv mix.meat mix.ctx .rabbinicMeat)
      (ml : MilkTier) (dl : MilkClassDeriv mix.liquid ml)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act .mutar
  | cook_permitted_chayah_milk
      (dm : MeatClassDeriv mix.meat mix.ctx .torahLivestockFlesh)
      (dl : MilkClassDeriv mix.liquid .chayahMilk)
      (cm : CookingMethod) (h_act : act = .cook cm) :
      IntrinsicDeriv mix act .mutar

def IntrinsicDeriv.anchor
    [NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {mix : FoodMixture} {act : MixtureAction} {r : Ruling} :
    IntrinsicDeriv mix act r → SourceAnchor
  | .torah_fire_cooked dm dl _                   => torahFireAnchor dm dl
  | .rabbinic_non_fire_livestock _ _ _ _         => nonFireActionAnchor act
  | .rabbinic_milk_with_livestock _ dl _         => dl.toDerivationNode.anchor
  | .rabbinic_chayah_milk_eat _ _ _ _            => Seif03a.anchorChayahMilk
  | .neveilah_fire_cook _ _ _                    => Seif03a.anchorNeveilahCookTorah
  | .neveilah_non_fire_cook _ _ _                => Seif06b.anchorNonFire
  | .neveilah_rabbinic_milk_cook _ dl _ _        => dl.toDerivationNode.anchor
  | .neveilah_fire_hanaah_assur _ _ _ _          => Seif03a.anchorNeveilahHanaahAssur
  | .neveilah_fire_hanaah_mutar _ _ _ _          => Seif03a.anchorNeveilahHanaahMutar
  | .neveilah_eat_ein_issur _ _ _ _ _ _          => Seif03a.anchorNeveilahEatEinIssur
  | .neveilah_cook_chayah_milk _ _ _ _           => Seif03a.anchorChayahMilk
  | .rabbinic_meat_eat dm _ _ _ _ _              => dm.toDerivationNode.anchor
  | .excluded_meat dm _ _                        => dm.toDerivationNode.anchor
  | .non_milk _ _ dl                             => dl.toDerivationNode.anchor
  | .benefit_permitted_non_doraisa _ _ _ _ _ _ _ => Seif01.anchorHanaah
  | .cook_permitted_rabbinic_meat dm _ _ _ _     => dm.toDerivationNode.anchor
  | .cook_permitted_chayah_milk _ _ _ _          => Seif03a.anchorChayahMilk

def IntrinsicDeriv.toDerivationNode
    [NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {mix : FoodMixture} {act : MixtureAction} {r : Ruling}
    (d : IntrinsicDeriv mix act r) : DerivationNode :=
  match d with
  | .torah_fire_cooked dm dl _ =>
    .node "YD87.intrinsic.torah_fire_cooked"
      "Intrinsic Basar B'Chalav -> ASSUR (D'Oraisa — Lav)"
      (torahFireAnchor dm dl) [("action", act.pretty), ("fireCooked", "true")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_non_fire_livestock dm dl _ _ =>
    .node "YD87.intrinsic.rabbinic_non_fire_livestock"
      "Intrinsic Basar B'Chalav (non-fire/cold livestock + milk) -> ASSUR (D'Rabbanan)"
      (nonFireActionAnchor act) [("action", act.pretty), ("fireCooked", "false")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_milk_with_livestock dm dl _ =>
    let dlNode := dl.toDerivationNode
    .node "YD87.intrinsic.rabbinic_milk_with_livestock"
      "Intrinsic Basar B'Chalav (livestock + Rabbinic milk) -> ASSUR (D'Rabbanan)"
      dlNode.anchor [("action", act.pretty)] []
      [dm.toDerivationNode, dlNode]
  | .rabbinic_chayah_milk_eat dm dl _ _ =>
    .node "YD87.intrinsic.rabbinic_chayah_milk_eat"
      "Intrinsic Basar B'Chalav (eating livestock with chayah milk) -> ASSUR (D'Rabbanan)"
      Seif03a.anchorChayahMilk [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_fire_cook dm dl _ =>
    .node "YD87.intrinsic.neveilah_fire_cook"
      "Cooking neveilah/treifah kosher livestock flesh in kosher milk over fire -> ASSUR (D'Oraisa — Lav, L'Kuli Alma per Rambam MA 9:6)"
      Seif03a.anchorNeveilahCookTorah [("action", act.pretty), ("fireCooked", "true")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_non_fire_cook dm dl _ =>
    .node "YD87.intrinsic.neveilah_non_fire_cook"
      "Non-fire cooking of neveilah kosher livestock in kosher milk -> ASSUR (D'Rabbanan)"
      Seif06b.anchorNonFire [("action", act.pretty), ("fireCooked", "false")] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_rabbinic_milk_cook dm dl _ _ =>
    let dlNode := dl.toDerivationNode
    .node "YD87.intrinsic.neveilah_rabbinic_milk_cook"
      "Cooking neveilah kosher livestock in Rabbinic milk -> ASSUR (D'Rabbanan)"
      dlNode.anchor [("action", act.pretty)] []
      [dm.toDerivationNode, dlNode]
  | .neveilah_fire_hanaah_assur dm dl _ _ =>
    .node "YD87.intrinsic.neveilah_fire_hanaah_assur"
      "Deriving hana'ah from neveilah kosher livestock fire-cooked in milk -> ASSUR (D'Oraisa — Lav, Chasam Sofer YD 92 / Kanfei Yonah / Rashba)"
      Seif03a.anchorNeveilahHanaahAssur [("action", act.pretty), ("fireCooked", "true")]
      [⟨disputeNeveilahInMilkHanaah, true⟩]
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_fire_hanaah_mutar dm dl _ _ =>
    .node "YD87.intrinsic.neveilah_fire_hanaah_mutar"
      "Deriving hana'ah from neveilah kosher livestock fire-cooked in milk -> MUTAR (ein issur chal al issur, Rambam Kerisus 3:4 / Dagul Merevava / Aruch HaShulchan 87:12)"
      Seif03a.anchorNeveilahHanaahMutar [("action", act.pretty), ("fireCooked", "true")]
      [⟨disputeNeveilahInMilkHanaah, false⟩]
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_eat_ein_issur dm _ dl _ _ _ =>
    .node "YD87.intrinsic.neveilah_eat_ein_issur"
      "Basar B'Chalav eating lashes do not take effect on neveilah (ein issur chal al issur, Rambam MA 9:6); eating remains ASSUR D'Oraisa under Neveilah (Siman 79)"
      Seif03a.anchorNeveilahEatEinIssur [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .neveilah_cook_chayah_milk dm dl _ _ =>
    .node "YD87.intrinsic.neveilah_cook_chayah_milk"
      "Intrinsic Basar B'Chalav does not forbid cooking with wild game (chayah) milk"
      Seif03a.anchorChayahMilk [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .rabbinic_meat_eat dm _ dl _ _ _ =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.rabbinic_meat_eat"
      "Intrinsic Basar B'Chalav (eating Rabbinic meat with milk) -> ASSUR (D'Rabbanan)"
      dmNode.anchor [("action", act.pretty)] []
      [dmNode, dl.toDerivationNode]
  | .excluded_meat dm _ dl =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.excluded_meat"
      "Intrinsic Basar B'Chalav does not apply (meat portion is excluded from Basar B'Chalav)"
      dmNode.anchor [("action", act.pretty)] [] [dmNode, dl.toDerivationNode]
  | .non_milk _ dm dl =>
    let dlNode := dl.toDerivationNode
    .node "YD87.intrinsic.non_milk"
      "Intrinsic Basar B'Chalav does not apply (liquid is not halachic milk)"
      dlNode.anchor [("action", act.pretty)] [] [dm.toDerivationNode, dlNode]
  | .benefit_permitted_non_doraisa _ dm _ dl _ _ _ =>
    .node "YD87.intrinsic.benefit_permitted_non_doraisa"
      "Intrinsic Basar B'Chalav does not forbid hana'ah on non-D'Oraisa mixtures"
      Seif01.anchorHanaah [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]
  | .cook_permitted_rabbinic_meat dm _ dl _ _ =>
    let dmNode := dm.toDerivationNode
    .node "YD87.intrinsic.cook_permitted_rabbinic_meat"
      "Intrinsic Basar B'Chalav does not forbid cooking Rabbinic meat (chayah/of/etc.) with milk"
      dmNode.anchor [("action", act.pretty)] []
      [dmNode, dl.toDerivationNode]
  | .cook_permitted_chayah_milk dm dl _ _ =>
    .node "YD87.intrinsic.cook_permitted_chayah_milk"
      "Intrinsic Basar B'Chalav does not forbid cooking with wild game (chayah) milk"
      Seif03a.anchorChayahMilk [("action", act.pretty)] []
      [dm.toDerivationNode, dl.toDerivationNode]

/-- Exhaustive constructive deriver for `intrinsicBasarBeChalav mix act`. -/
def deriveIntrinsic
    [neveilahHanaah : NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) :
    Σ r : Ruling, IntrinsicDeriv mix act r :=
  match deriveMeatClass mix.meat mix.ctx, deriveMilkClass mix.liquid with
  | ⟨.excluded, dm⟩, ⟨ml, dl⟩ => ⟨.mutar, .excluded_meat dm ml dl⟩
  | ⟨mc, dm⟩, ⟨.nonMilk, dl⟩ => ⟨.mutar, .non_milk mc dm dl⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.torahMilk, dl⟩ =>
    match hf : isFireCookedAction act with
    | true => ⟨.assur .doraisa, .torah_fire_cooked dm dl hf⟩
    | false =>
      match act, hf with
      | .cook _, hf' => ⟨.assur .derabanan, .rabbinic_non_fire_livestock dm dl hf' trivial⟩
      | .eat _, hf'  => ⟨.assur .derabanan, .rabbinic_non_fire_livestock dm dl hf' trivial⟩
      | .benefit st, hf' =>
        ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .torahMilk dl st rfl
          (fun ⟨_, _, htrue⟩ => by rw [hf'] at htrue; cases htrue)⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.rabbinicMilk, dl⟩ =>
    match act with
    | .cook _ => ⟨.assur .derabanan, .rabbinic_milk_with_livestock dm dl trivial⟩
    | .eat _  => ⟨.assur .derabanan, .rabbinic_milk_with_livestock dm dl trivial⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .rabbinicMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.torahLivestockFlesh, dm⟩, ⟨.chayahMilk, dl⟩ =>
    match act with
    | .eat st  => ⟨.assur .derabanan, .rabbinic_chayah_milk_eat dm dl st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_chayah_milk dm dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .torahLivestockFlesh dm .chayahMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.neveilahLivestockFlesh, dm⟩, ⟨.torahMilk, dl⟩ =>
    match act with
    | .cook .fire       => ⟨.assur .doraisa, .neveilah_fire_cook dm dl rfl⟩
    | .cook .smoked     => ⟨.assur .derabanan, .neveilah_non_fire_cook dm dl (Or.inl rfl)⟩
    | .cook .hotSprings => ⟨.assur .derabanan, .neveilah_non_fire_cook dm dl (Or.inr rfl)⟩
    | .eat st           => ⟨.mutar, .neveilah_eat_ein_issur dm .torahMilk dl (fun h => nomatch h) st rfl⟩
    | .benefit (.cooked .fire) =>
      match hnh : neveilahHanaah.forbidsHanaah with
      | true  => ⟨.assur .doraisa, .neveilah_fire_hanaah_assur dm dl rfl hnh⟩
      | false => ⟨.mutar, .neveilah_fire_hanaah_mutar dm dl rfl hnh⟩
    | .benefit (.cooked .smoked) =>
      ⟨.mutar, .benefit_permitted_non_doraisa .neveilahLivestockFlesh dm .torahMilk dl (.cooked .smoked) rfl
        (fun ⟨_, _, hf⟩ => nomatch hf)⟩
    | .benefit (.cooked .hotSprings) =>
      ⟨.mutar, .benefit_permitted_non_doraisa .neveilahLivestockFlesh dm .torahMilk dl (.cooked .hotSprings) rfl
        (fun ⟨_, _, hf⟩ => nomatch hf)⟩
    | .benefit .cold =>
      ⟨.mutar, .benefit_permitted_non_doraisa .neveilahLivestockFlesh dm .torahMilk dl .cold rfl
        (fun ⟨_, _, hf⟩ => nomatch hf)⟩
  | ⟨.neveilahLivestockFlesh, dm⟩, ⟨.rabbinicMilk, dl⟩ =>
    match act with
    | .cook cm => ⟨.assur .derabanan, .neveilah_rabbinic_milk_cook dm dl cm rfl⟩
    | .eat st  => ⟨.mutar, .neveilah_eat_ein_issur dm .rabbinicMilk dl (fun h => nomatch h) st rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .neveilahLivestockFlesh dm .rabbinicMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.neveilahLivestockFlesh, dm⟩, ⟨.chayahMilk, dl⟩ =>
    match act with
    | .cook cm => ⟨.mutar, .neveilah_cook_chayah_milk dm dl cm rfl⟩
    | .eat st  => ⟨.mutar, .neveilah_eat_ein_issur dm .chayahMilk dl (fun h => nomatch h) st rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .neveilahLivestockFlesh dm .chayahMilk dl st rfl
        (fun ⟨_, hml, _⟩ => nomatch hml)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.torahMilk, dl⟩ =>
    match act with
    | .eat st  => ⟨.assur .derabanan, .rabbinic_meat_eat dm .torahMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .torahMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .torahMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => by rcases hmc with h | h <;> nomatch h)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.rabbinicMilk, dl⟩ =>
    match act with
    | .eat st  => ⟨.assur .derabanan, .rabbinic_meat_eat dm .rabbinicMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .rabbinicMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .rabbinicMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => by rcases hmc with h | h <;> nomatch h)⟩
  | ⟨.rabbinicMeat, dm⟩, ⟨.chayahMilk, dl⟩ =>
    match act with
    | .eat st  => ⟨.assur .derabanan, .rabbinic_meat_eat dm .chayahMilk dl (fun h => nomatch h) st rfl⟩
    | .cook cm => ⟨.mutar, .cook_permitted_rabbinic_meat dm .chayahMilk dl cm rfl⟩
    | .benefit st =>
      ⟨.mutar, .benefit_permitted_non_doraisa .rabbinicMeat dm .chayahMilk dl st rfl
        (fun ⟨hmc, _, _⟩ => by rcases hmc with h | h <;> nomatch h)⟩

/-- **Exact Intrinsic Soundness Theorem:** `deriveIntrinsic` agrees identically with
`intrinsicBasarBeChalav` across every `FoodMixture`, `MixtureAction`, and shita. -/
theorem deriveIntrinsic_eq_eval
    [neveilahHanaah : NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) :
    (deriveIntrinsic mix act).1 = intrinsicBasarBeChalav mix act := by
  unfold deriveIntrinsic intrinsicBasarBeChalav Seif01.evalTorahLivestockAction
         Seif01.evalRabbinicMeatAction Seif03a.evalNeveilahAction
  have hm := deriveMeatClass_eq_classifyMeat mix.meat mix.ctx
  have hl := deriveMilkClass_eq_classifyMilk mix.liquid
  rw [← hm, ← hl]
  rcases deriveMeatClass mix.meat mix.ctx with ⟨mc, dm⟩
  rcases deriveMilkClass mix.liquid with ⟨ml, dl⟩
  rcases neveilahHanaah with ⟨bnh⟩
  cases mc <;> cases ml <;> cases act with
  | cook m => cases m <;> rfl
  | eat st => cases st with | cold => rfl | cooked m => cases m <;> rfl
  | benefit st => cases st with | cold => rfl | cooked m => cases m <;> cases bnh <;> rfl

/-- Whether evaluating `resembledTorahDish mix act` actually consults
`MarisAyinOnTemeahRule` (true only for *l'chatchila* cooking of non-kosher
milk or non-kosher flesh with kosher milk). Exhaustive (zero wildcards). -/
def consultsMarisAyinOnTemeah (mix : FoodMixture) (act : MixtureAction) : Bool :=
  match mix.ctx with
  | .bdieved => false
  | .lchatchila =>
    match act with
    | .eat _ | .benefit _ => false
    | .cook _ =>
      match mix.liquid with
      | .liveAnimalMilk .behemahTemeah _
      | .deadAnimalMilk .behemahTemeah
      | .maleAnimalMilk .behemahTemeah => true
      | .liveAnimalMilk (.behemahTehorah _ _) _
      | .rawWheyNesiuvai =>
        match mix.meat with
        | .behemahTemeah .flesh | .behemahTemeah .shalilFetus => true
        | .behemahTemeah .nonFleshStructural | .behemahTemeah .blood => false
        | .behemahTehorah _ _ _ | .chayahTehorah _ _ | .ofTahor _ _
        | .dagTahor _ | .chagavTahor _ | .human _ => false
      | .liveAnimalMilk (.chayahTehorah _) _ | .liveAnimalMilk .human _
      | .deadAnimalMilk (.behemahTehorah _ _) | .deadAnimalMilk (.chayahTehorah _) | .deadAnimalMilk .human
      | .maleAnimalMilk (.behemahTehorah _ _) | .maleAnimalMilk (.chayahTehorah _) | .maleAnimalMilk .human
      | .boiledClearWheyWater | .stomachMilkTzalul | .stomachMilkKarush | .pareveSubstitute => false

/-- Exhaustive typed anchor lookup for `resembledTorahDish` cases (zero wildcards on `MilkSubstance`). -/
private def marisAyinAnchor (mix : FoodMixture) : SourceAnchor :=
  match mix.liquid with
  | .pareveSubstitute => Seif03b.anchorRemaAlmond
  | .liveAnimalMilk .human _ => Seif04.anchorHumanMilk
  | .liveAnimalMilk (.behemahTehorah _ _) _
  | .liveAnimalMilk .behemahTemeah _
  | .liveAnimalMilk (.chayahTehorah _) _
  | .deadAnimalMilk _ | .maleAnimalMilk _ | .rawWheyNesiuvai
  | .boiledClearWheyWater | .stomachMilkTzalul | .stomachMilkKarush => Seif04.anchorRemaTemeah

/-- Exhaustive helper collecting all *Mar'is Ayin* `DisputeSide`s consulted on a lookalike path
(zero wildcards on `Ruling`). -/
private def marisAyinDisputes
    [maRule : MarisAyinOnDerabananRule] [tem : MarisAyinOnTemeahRule]
    (mix : FoodMixture) (act : MixtureAction) (resembled : Ruling) : List DisputeSide :=
  let temSide : List DisputeSide :=
    if consultsMarisAyinOnTemeah mix act then [⟨disputeMarisAyinOnTemeah, tem.forbidsCookingLchatchila⟩]
    else []
  let derabSide : List DisputeSide :=
    match resembled with
    | .assur .derabanan => [⟨disputeMarisAyinOnDerabanan, maRule.appliesOnDerabanan⟩]
    | .assur .doraisa   => []
    | .mutar            => []
  temSide ++ derabSide

/-- Truthful citation rationale when `applyMarisAyin` resolves to `.mutar`, distinguishing:
1. `resembled == .mutar` (e.g., fish/locusts/finished egg + almond milk — no *Mar'is Ayin* at all),
2. visible *Heker* present (`hasHeker && hekerEff`), vs.
3. *Ein Mar'is Ayin b'Derabanan* (Rema YD 87:3). -/
def marisAyinResolvedPrinciple (resembled : Ruling) (hasHeker hekerEff : Bool) : String :=
  if resembled == .mutar then
    "Look-alike mixture is not prohibited under Siman 87 (no Mar'is Ayin)"
  else if hasHeker && hekerEff then
    "Visible Heker (e.g., almonds) resolves Mar'is Ayin"
  else
    "Resembled prohibition is D'Rabbanan only (Ein Mar'is Ayin b'Derabanan)"

/-- Constructive `Type`-valued derivation of the full Siman 87 verdict (intrinsic + *Mar'is Ayin*). -/
inductive Siman87Deriv
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : ScopedVerdict → Type where
  | intrinsic_prohibits
      (tier : NormTier)
      (di : IntrinsicDeriv mix act (.assur tier)) :
      Siman87Deriv mix act (.applies .basarBeChalav tier di.anchor.toCitation)
  | no_maris_ayin
      (di : IntrinsicDeriv mix act .mutar)
      (h_none : resembledTorahDish mix act = none) :
      Siman87Deriv mix act (.notApplicable .basarBeChalav di.anchor.toCitation)
  | maris_ayin_resolved
      (di : IntrinsicDeriv mix act .mutar)
      (resembled : Ruling) (hekerEff : Bool)
      (h_some : resembledTorahDish mix act = some (resembled, hekerEff))
      (h_mutar : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .mutar) :
      Siman87Deriv mix act
        (.notApplicable .marisAyin
          ⟨(marisAyinAnchor mix).ref, marisAyinResolvedPrinciple resembled mix.hasHeker hekerEff⟩)
  | maris_ayin_prohibits
      (di : IntrinsicDeriv mix act .mutar)
      (resembled : Ruling) (hekerEff : Bool) (tier : NormTier)
      (h_some : resembledTorahDish mix act = some (resembled, hekerEff))
      (h_assur : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff = .assur tier) :
      Siman87Deriv mix act (.applies .marisAyin tier (marisAyinAnchor mix).toCitation)

def Siman87Deriv.findings
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict} :
    Siman87Deriv mix act v → List IssurFinding
  | .intrinsic_prohibits .doraisa di => [⟨.basarBeChalav, .doraisa .lav, di.anchor⟩]
  | .intrinsic_prohibits .derabanan di => [⟨.basarBeChalav, .derabanan, di.anchor⟩]
  | .no_maris_ayin _ _ => []
  | .maris_ayin_resolved _ _ _ _ _ => []
  | .maris_ayin_prohibits _ _ _ .doraisa _ _ => [⟨.marisAyin, .doraisa .lav, marisAyinAnchor mix⟩]
  | .maris_ayin_prohibits _ _ _ .derabanan _ _ => [⟨.marisAyin, .derabanan, marisAyinAnchor mix⟩]

def Siman87Deriv.toDerivationNode
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [tem : MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict} :
    Siman87Deriv mix act v → DerivationNode
  | .intrinsic_prohibits .doraisa di =>
    .node "YD87.verdict.intrinsic_doraisa"
      "Siman 87 Basar B'Chalav applies -> ASSUR (D'Oraisa — Lav)"
      di.anchor [("issur", "Basar B'Chalav"), ("severity", "D'Oraisa — Lav (Malkos)")] []
      [di.toDerivationNode]
  | .intrinsic_prohibits .derabanan di =>
    .node "YD87.verdict.intrinsic_derabanan"
      "Siman 87 Basar B'Chalav applies -> ASSUR (D'Rabbanan)"
      di.anchor [("issur", "Basar B'Chalav"), ("severity", "D'Rabbanan")] []
      [di.toDerivationNode]
  | .no_maris_ayin di _ =>
    let ds : List DisputeSide :=
      if consultsMarisAyinOnTemeah mix act then [⟨disputeMarisAyinOnTemeah, tem.forbidsCookingLchatchila⟩]
      else []
    .node "YD87.verdict.not_applicable"
      "Siman 87 Basar B'Chalav & Mar'is Ayin do not apply -> Not Applicable"
      di.anchor [("marisAyinLookalike", "none")] ds [di.toDerivationNode]
  | .maris_ayin_resolved di resembled hekerEff _ _ =>
    let anc := marisAyinAnchor mix
    let ds := marisAyinDisputes mix act resembled
    let reason :=
      match resembled with
      | .mutar =>
        "Resembled dish is itself permitted under Basar B'Chalav (no Mar'is Ayin)"
      | .assur .derabanan =>
        if mix.hasHeker && hekerEff then "Visible Heker resolves Mar'is Ayin"
        else "Resembled dish is only D'Rabbanan (Ein Mar'is Ayin b'Derabanan)"
      | .assur .doraisa =>
        "Visible Heker resolves Mar'is Ayin"
    .node "YD87.verdict.maris_ayin_resolved"
      s!"Mar'is Ayin resolved ({reason}) -> Not Applicable"
      anc
      [("resembledRuling", resembled.pretty), ("hasHeker", toString mix.hasHeker),
       ("hekerEffective", toString hekerEff)]
      ds [di.toDerivationNode]
  | .maris_ayin_prohibits di resembled hekerEff tier _ _ =>
    let anc := marisAyinAnchor mix
    let ds := marisAyinDisputes mix act resembled
    .node "YD87.verdict.maris_ayin_prohibits"
      s!"Mar'is Ayin applies -> ASSUR ({Ruling.pretty (.assur tier)})"
      anc
      [("resembledRuling", resembled.pretty), ("hasHeker", toString mix.hasHeker),
       ("hekerEffective", toString hekerEff)]
      ds [di.toDerivationNode]

/-- Constructive deriver for Siman 87:1–9 returning both the `ScopedVerdict` and its
kernel-checked `Siman87Deriv` proof tree. -/
def deriveSiman87
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) :
    Σ v : ScopedVerdict, Siman87Deriv mix act v :=
  match deriveIntrinsic mix act with
  | ⟨.assur tier, di⟩ => ⟨_, .intrinsic_prohibits tier di⟩
  | ⟨.mutar, di⟩ =>
    match hr : resembledTorahDish mix act with
    | none => ⟨_, .no_maris_ayin di hr⟩
    | some (resembled, hekerEff) =>
      match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar      => ⟨_, .maris_ayin_resolved di resembled hekerEff hr hma⟩
      | .assur tier => ⟨_, .maris_ayin_prohibits di resembled hekerEff tier hr hma⟩

/-- Convert `deriveSiman87` into a uniform `CertifiedStep`. -/
def deriveSiman87Step
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : CertifiedStep :=
  let d := deriveSiman87 mix act
  { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }

/-- **Soundness Theorem (`deriveSiman87` vs. `evalBasarBeChalavRuling`):**
The proof-carrying Siman 87 deriver ALWAYS yields the exact same floor ruling as
`evalBasarBeChalavRuling`, for every `FoodMixture`, `MixtureAction`, and shita. -/
theorem deriveSiman87_floorRuling_eq_eval
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) :
    (deriveSiman87 mix act).1.floorRuling = evalBasarBeChalavRuling mix act := by
  unfold deriveSiman87 evalBasarBeChalavRuling
  have hi := deriveIntrinsic_eq_eval mix act
  rw [← hi]
  rcases deriveIntrinsic mix act with ⟨r, di⟩
  cases r with
  | assur tier =>
    dsimp only
    cases hr : resembledTorahDish mix act with
    | none => rfl
    | some val =>
      rcases val with ⟨resembled, hekerEff⟩
      simp [ScopedVerdict.floorRuling, applyMarisAyin]
  | mutar =>
    dsimp only
    split
    · rename_i hr; simp [hr, ScopedVerdict.floorRuling]
    · rename_i resembled hekerEff hr
      simp only [hr]
      split
      · rename_i hma; simp [hma, ScopedVerdict.floorRuling]
      · rename_i tier hma; simp [hma, ScopedVerdict.floorRuling]

/-- **Soundness & Completeness Bridge to `BasarBeChalavProhibits`:**
The constructive `Type`-valued derivation forbids at tier `t` iff `BasarBeChalavProhibits mix act t`. -/
theorem deriveSiman87_iff_prohibits
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) (t : NormTier) :
    (deriveSiman87 mix act).1.floorRuling = .assur t ↔ BasarBeChalavProhibits mix act t := by
  rw [deriveSiman87_floorRuling_eq_eval]
  exact evalBasarBeChalav_iff_prohibits mix act t

/-- **Anti-Drift Regression Theorem 1 (Constructive Citation Permanence):**
Under Mechaber (`male.isRabbinicMilk = true`), cooking chicken in `maleAnimalMilk`
derives `YD87.intrinsic.cook_permitted_rabbinic_meat` (citing SA YD 87:3 — cooking
poultry with milk is permitted), NEVER citing *hana'ah*! -/
theorem chicken_cooked_in_male_milk_cites_cook_not_hanaah :
    letI := ShitaMechaber.instNeveilahHanaah
    letI := ShitaMechaber.instMarisDerabanan
    letI := ShitaMechaber.instMarisTemeah
    letI := ShitaMechaber.instMaleMilk
    letI := ShitaMechaber.instRawWhey
    letI := ShitaMechaber.instStomachMilk
    letI := ShitaMechaber.instMeorahBgidin
    letI := ShitaMechaber.instSoftShellEgg
    let mix : FoodMixture :=
      ⟨.ofTahor .flesh .kosher, .maleAnimalMilk (.behemahTehorah .shor), false, .lchatchila⟩
    let step := deriveSiman87Step mix (.cook .fire)
    step.verdict.floorRuling = .mutar ∧
    step.verdict.citation.source = Seif03a.anchorChayahOf.ref ∧
    "YD87.intrinsic.cook_permitted_rabbinic_meat" ∈ step.derivation.collectRuleIds ∧
    "YD87.intrinsic.benefit_permitted_non_doraisa" ∉ step.derivation.collectRuleIds := by
  decide

/-- **Anti-Drift Regression Theorem 2 (Constructive Citation Permanence):**
Under Mechaber (`male.isRabbinicMilk = true`), eating pork in `maleAnimalMilk`
derives `YD87.intrinsic.excluded_meat` (citing SA YD 87:3 — non-kosher animal
excluded from *Basar B'Chalav*), NEVER citing *hana'ah*! -/
theorem pork_eaten_in_male_milk_cites_excluded_meat_not_hanaah :
    letI := ShitaMechaber.instNeveilahHanaah
    letI := ShitaMechaber.instMarisDerabanan
    letI := ShitaMechaber.instMarisTemeah
    letI := ShitaMechaber.instMaleMilk
    letI := ShitaMechaber.instRawWhey
    letI := ShitaMechaber.instStomachMilk
    letI := ShitaMechaber.instMeorahBgidin
    letI := ShitaMechaber.instSoftShellEgg
    let mix : FoodMixture :=
      ⟨.behemahTemeah .flesh, .maleAnimalMilk (.behemahTehorah .shor), false, .lchatchila⟩
    let step := deriveSiman87Step mix (.eat (.cooked .fire))
    step.verdict.floorRuling = .mutar ∧
    step.verdict.citation.source = Seif03a.anchorExcluded.ref ∧
    "YD87.intrinsic.excluded_meat" ∈ step.derivation.collectRuleIds ∧
    "YD87.intrinsic.benefit_permitted_non_doraisa" ∉ step.derivation.collectRuleIds := by
  decide

/-! ## 3. Multi-Issur Execution Plumbing & Trace-Guided `DisputeTree` Resolution -/

/-- Citation-bearing `ScopedVerdict` for Siman 87 (*Basar B'Chalav* & *Mar'is Ayin*),
extracted directly from the constructive kernel-checked derivation `deriveSiman87`. -/
def evalBasarBeChalavVerdict
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : ScopedVerdict :=
  (deriveSiman87 mix act).1

/-- **Full Combined Psak**: Evaluates BOTH baseline kashrus (*Ma'achalos Asuros* & *Dam*)
AND Siman 87 (*Basar B'Chalav* + *Mar'is Ayin*) and merges them safely via `combineVerdicts`. -/
def evalFullPsak
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  combineVerdicts (evalBasicKashrus mix act ++ [evalBasarBeChalavVerdict mix act])

/-- Evaluate a `FoodMixture` and `MixtureAction` under a specific `Shita87` bundle. -/
def evalFullPsakWithShita (s : Shita87) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  letI := s.neveilahInMilkHanaah
  letI := s.marisOnDerabanan
  letI := s.marisOnTemeah
  letI := s.maleMilk
  letI := s.rawWhey
  letI := s.stomachMilk
  letI := s.meorahBgidinEgg
  letI := s.softShellEgg
  evalFullPsak mix act

/-- Evaluate a `FoodMixture` and `MixtureAction` for a `NamedPosek`. -/
def evalFullPsakForPosek (p : NamedPosek) (mix : FoodMixture) (act : MixtureAction) : PsakResult :=
  evalFullPsakWithShita p.shita87 mix act

/-- Returns all named *Poskim* in our registry who rule fully `MUTAR` on `(mix, act)`. -/
def poskimWhoPermit (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => (evalFullPsakForPosek p mix act).ruling.isPermitted)

/-- Returns all named *Poskim* in our registry who forbid `(mix, act)`. -/
def poskimWhoForbid (mix : FoodMixture) (act : MixtureAction) : List NamedPosek :=
  allNamedPoskim.filter (fun p => !(evalFullPsakForPosek p mix act).ruling.isPermitted)

/-- Map a `Shita87` bundle to a dispute valuation function `String → Bool` across all 8 axes. -/
def Shita87.toValuation (s : Shita87) (id : String) : Bool :=
  if id == disputeMarisAyinOnDerabanan.id then s.marisOnDerabanan.appliesOnDerabanan
  else if id == disputeMarisAyinOnTemeah.id then s.marisOnTemeah.forbidsCookingLchatchila
  else if id == disputeMaleAnimalMilk.id then s.maleMilk.isRabbinicMilk
  else if id == disputeRawWhey.id then s.rawWhey.isDoraisa
  else if id == disputeLiquidStomachMilk.id then s.stomachMilk.forbidsLiquidStomachMilk
  else if id == disputeUnlaidEggMeorahBgidin.id then s.meorahBgidinEgg.forbidsMeorahBgidin
  else if id == disputeUnlaidEggSoftShell.id then s.softShellEgg.strictLchatchila
  else if id == disputeNeveilahInMilkHanaah.id then s.neveilahInMilkHanaah.forbidsHanaah
  else false

/-- Lazily query ONLY the single milk *machlokes* axis (0 or 1 axis!) relevant
to `liq`, matching exhaustively over `MilkSubstance` and `MammalKind`. -/
def askMilkShita (liq : MilkSubstance) :
    DisputeTree (MaleAnimalMilkRule × RawWheyRule × LiquidStomachMilkRule) :=
  match liq with
  | .rawWheyNesiuvai => do
    let b ← DisputeTree.ask disputeRawWhey
    pure (⟨true⟩, ⟨b⟩, ⟨false⟩)
  | .maleAnimalMilk (.behemahTehorah _ _) => do
    let b ← DisputeTree.ask disputeMaleAnimalMilk
    pure (⟨b⟩, ⟨true⟩, ⟨false⟩)
  | .stomachMilkTzalul => do
    let b ← DisputeTree.ask disputeLiquidStomachMilk
    pure (⟨true⟩, ⟨true⟩, ⟨b⟩)
  | .liveAnimalMilk (.behemahTehorah _ _) _
  | .liveAnimalMilk (.chayahTehorah _) _
  | .liveAnimalMilk .behemahTemeah _ | .liveAnimalMilk .human _
  | .deadAnimalMilk (.behemahTehorah _ _)
  | .deadAnimalMilk (.chayahTehorah _)
  | .deadAnimalMilk .behemahTemeah | .deadAnimalMilk .human
  | .boiledClearWheyWater
  | .maleAnimalMilk (.chayahTehorah _) | .maleAnimalMilk .behemahTemeah | .maleAnimalMilk .human
  | .stomachMilkKarush | .pareveSubstitute =>
    pure (⟨true⟩, ⟨true⟩, ⟨false⟩)

/-- Exact trace predicate: true ONLY when `classifyMeat` consults `UnlaidEggMeorahBgidinRule`,
i.e., `.ofTahor (.eggUnlaid st) _` with `st.hasWhite = true ∧ st.attachedToGidin = true`. -/
def consultsMeorahBgidinDispute (m : MeatPortion) : Bool :=
  match m with
  | .ofTahor (.eggUnlaid st) _ => st.hasWhite && st.attachedToGidin
  | .ofTahor .flesh _ | .ofTahor .blood _ | .ofTahor .eggFinished _ | .ofTahor .eggUnfinishedYolkOnly _ => false
  | .behemahTehorah _ _ _ | .behemahTemeah _ | .chayahTehorah _ _
  | .dagTahor _ | .chagavTahor _ | .human _ => false

/-- Exact trace predicate: true ONLY when `classifyMeat` consults `UnlaidEggSoftShellRule`,
i.e., `.ofTahor (.eggUnlaid ⟨true, false, false⟩) _` under `.lchatchila`. -/
def consultsSoftShellDispute (m : MeatPortion) (ctx : RulingContext) : Bool :=
  match ctx with
  | .bdieved => false
  | .lchatchila =>
    match m with
    | .ofTahor (.eggUnlaid st) _ => st.hasWhite && !st.attachedToGidin && !st.hasHardShell
    | .ofTahor .flesh _ | .ofTahor .blood _ | .ofTahor .eggFinished _ | .ofTahor .eggUnfinishedYolkOnly _ => false
    | .behemahTehorah _ _ _ | .behemahTemeah _ | .chayahTehorah _ _
    | .dagTahor _ | .chagavTahor _ | .human _ => false

/-- Lazily query AT MOST ONE YD 87:5 unlaid-egg *machlokes* axis (`meorahBgidin` OR
`softShell`) ONLY when reached by control flow (0-waste branching!). -/
def askUnlaidEggShita (m : MeatPortion) (ctx : RulingContext) :
    DisputeTree (UnlaidEggMeorahBgidinRule × UnlaidEggSoftShellRule) :=
  if consultsMeorahBgidinDispute m then do
    let b ← DisputeTree.ask disputeUnlaidEggMeorahBgidin
    pure (⟨b⟩, ⟨false⟩)
  else if consultsSoftShellDispute m ctx then do
    let b ← DisputeTree.ask disputeUnlaidEggSoftShell
    pure (⟨false⟩, ⟨b⟩)
  else
    pure (⟨false⟩, ⟨false⟩)

/-- Exact trace predicate: true ONLY when `evalNeveilahAction` consults `NeveilahInMilkHanaahRule`,
i.e., `neveilahLivestockFlesh` + `torahMilk` + `.benefit (.cooked .fire)`. Exhaustive (zero wildcards). -/
def consultsNeveilahHanaah (mc : MeatBasarClass) (ml : MilkTier) (act : MixtureAction) : Bool :=
  match mc with
  | .neveilahLivestockFlesh =>
    match ml with
    | .torahMilk =>
      match act with
      | .benefit (.cooked .fire) => true
      | .cook _ | .eat _ | .benefit .cold | .benefit (.cooked .smoked) | .benefit (.cooked .hotSprings) => false
    | .rabbinicMilk | .chayahMilk | .nonMilk => false
  | .torahLivestockFlesh | .rabbinicMeat | .excluded => false

/-- Lazily query `disputeNeveilahInMilkHanaah` ONLY when reached by control flow (0-waste branching!). -/
def askNeveilahHanaahShita (mc : MeatBasarClass) (ml : MilkTier) (act : MixtureAction) :
    DisputeTree NeveilahInMilkHanaahRule :=
  if consultsNeveilahHanaah mc ml act then do
    let b ← DisputeTree.ask disputeNeveilahInMilkHanaah
    pure ⟨b⟩
  else
    pure ⟨false⟩

/-- Helper packaging a `Siman87Deriv` into a `CertifiedStep`. -/
private def mkSiman87CertifiedStep
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    {mix : FoodMixture} {act : MixtureAction} {v : ScopedVerdict}
    (d : Siman87Deriv mix act v) : CertifiedStep :=
  { verdict := v, findings := d.findings, derivation := d.toDerivationNode }

/-- Trace-guided `DisputeTree CertifiedStep` for Siman 87:1–9, querying ONLY the
atomic *machlokes* axes reached by control flow (0-waste branching across all 8 axes). -/
def deriveSiman87StepTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree CertifiedStep := do
  let mws ← askMilkShita mix.liquid
  let egg ← askUnlaidEggShita mix.meat mix.ctx
  let nev ← askNeveilahHanaahShita
    (@classifyMeat egg.1 egg.2 mix.meat mix.ctx)
    (@classifyMilk mws.1 mws.2.1 mws.2.2 mix.liquid) act
  letI := mws.1
  letI := mws.2.1
  letI := mws.2.2
  letI := egg.1
  letI := egg.2
  letI := nev
  match deriveIntrinsic mix act with
  | ⟨.assur tier, di⟩ =>
    letI : MarisAyinOnDerabananRule := ⟨false⟩
    letI : MarisAyinOnTemeahRule := ⟨false⟩
    pure (mkSiman87CertifiedStep (.intrinsic_prohibits tier di))
  | ⟨.mutar, di⟩ => do
    let tem ←
      if consultsMarisAyinOnTemeah mix act then do
        let b ← DisputeTree.ask disputeMarisAyinOnTemeah
        pure (⟨b⟩ : MarisAyinOnTemeahRule)
      else
        pure (⟨false⟩ : MarisAyinOnTemeahRule)
    letI := tem
    match hr : resembledTorahDish mix act with
    | none =>
      letI : MarisAyinOnDerabananRule := ⟨false⟩
      pure (mkSiman87CertifiedStep (.no_maris_ayin di hr))
    | some (resembled, hekerEff) => do
      let maRule ←
        match resembled with
        | .assur .derabanan => do
          let b ← DisputeTree.ask disputeMarisAyinOnDerabanan
          pure (MarisAyinOnDerabananRule.mk b)
        | .assur .doraisa | .mutar =>
          pure (MarisAyinOnDerabananRule.mk false)
      letI := maRule
      match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        pure (mkSiman87CertifiedStep (.maris_ayin_resolved di resembled hekerEff hr hma))
      | .assur tier =>
        pure (mkSiman87CertifiedStep (.maris_ayin_prohibits di resembled hekerEff tier hr hma))

/-- Trace-guided `DisputeTree ScopedVerdict` for Siman 87 (projection of `deriveSiman87StepTree`). -/
def evalBasarBeChalavVerdictTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree ScopedVerdict :=
  (deriveSiman87StepTree mix act).map (·.verdict)

/-- Trace-guided multi-issur `DisputeTree` combining `BasicKashrus` + `Siman87`. -/
def evalFullPsakTree (mix : FoodMixture) (act : MixtureAction) : DisputeTree PsakResult :=
  combineVerdictTrees
    ((evalBasicKashrus mix act).map DisputeTree.leaf ++ [evalBasarBeChalavVerdictTree mix act])

/-- **Primary Dispute-Driven Query API (Trace-Guided `DisputeTree`):**
Returns a uniform `HalachicResolution` with ZERO `allConfigs` enumeration. -/
def evalResolution (mix : FoodMixture) (act : MixtureAction) : HalachicResolution :=
  (evalFullPsakTree mix act).toResolution

/-! ## 4. Trace-Equivalence & Universal *L'Kuli Alma* Soundness Theorems -/

private theorem askMilkShita_eval_rawWhey (v : String → Bool) :
    (askMilkShita .rawWheyNesiuvai).eval v = (⟨true⟩, ⟨v disputeRawWhey.id⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_maleMilk (s : KosherLivestock) (sh : ShechitaStatus) (v : String → Bool) :
    (askMilkShita (.maleAnimalMilk (.behemahTehorah s sh))).eval v =
      (⟨v disputeMaleAnimalMilk.id⟩, ⟨true⟩, ⟨false⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askMilkShita_eval_stomachMilk (v : String → Bool) :
    (askMilkShita .stomachMilkTzalul).eval v =
      (⟨true⟩, ⟨true⟩, ⟨v disputeLiquidStomachMilk.id⟩) := by
  simp [askMilkShita, Bind.bind, Pure.pure]

private theorem askUnlaidEggShita_eval_meorah (m : MeatPortion) (ctx : RulingContext)
    (v : String → Bool) (h : consultsMeorahBgidinDispute m = true) :
    (askUnlaidEggShita m ctx).eval v = (⟨v disputeUnlaidEggMeorahBgidin.id⟩, ⟨false⟩) := by
  simp [askUnlaidEggShita, h, Bind.bind, Pure.pure]

private theorem askUnlaidEggShita_eval_soft (m : MeatPortion) (ctx : RulingContext)
    (v : String → Bool)
    (h1 : consultsMeorahBgidinDispute m = false)
    (h2 : consultsSoftShellDispute m ctx = true) :
    (askUnlaidEggShita m ctx).eval v = (⟨false⟩, ⟨v disputeUnlaidEggSoftShell.id⟩) := by
  simp [askUnlaidEggShita, h1, h2, Bind.bind, Pure.pure]

private theorem askNeveilahHanaahShita_eval_true (v : String → Bool) :
    (askNeveilahHanaahShita .neveilahLivestockFlesh .torahMilk (.benefit (.cooked .fire))).eval v =
      ⟨v disputeNeveilahInMilkHanaah.id⟩ := by
  simp [askNeveilahHanaahShita, consultsNeveilahHanaah, Bind.bind, Pure.pure]

private theorem deriveMeatClass_askUnlaidEggShita
    (m : MeatPortion) (ctx : RulingContext) (v : String → Bool) :
    let egg := (askUnlaidEggShita m ctx).eval v
    (@deriveMeatClass egg.1 egg.2 m ctx).1 =
      (@deriveMeatClass ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ m ctx).1 ∧
    (@MeatClassDeriv.toDerivationNode egg.1 egg.2 m ctx _ (@deriveMeatClass egg.1 egg.2 m ctx).2).anchor =
      (@MeatClassDeriv.toDerivationNode ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ m ctx _
        (@deriveMeatClass ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ m ctx).2).anchor := by
  dsimp only
  cases m with
  | ofTahor part sh =>
    cases part with
    | eggUnlaid st =>
      rcases st with ⟨hw, hh, hg⟩
      cases hw <;> cases hh <;> cases hg <;> cases ctx
      all_goals try exact ⟨rfl, rfl⟩
      · -- hw = true, hh = false, hg = false, ctx = .lchatchila
        rw [askUnlaidEggShita_eval_soft _ _ v rfl rfl]
        cases v disputeUnlaidEggSoftShell.id <;> exact ⟨rfl, rfl⟩
      · -- hw = true, hh = false, hg = true, ctx = .lchatchila
        rw [askUnlaidEggShita_eval_meorah _ _ v rfl]
        cases v disputeUnlaidEggMeorahBgidin.id <;> exact ⟨rfl, rfl⟩
      · -- hw = true, hh = false, hg = true, ctx = .bdieved
        rw [askUnlaidEggShita_eval_meorah _ _ v rfl]
        cases v disputeUnlaidEggMeorahBgidin.id <;> exact ⟨rfl, rfl⟩
      · -- hw = true, hh = true, hg = true, ctx = .lchatchila
        rw [askUnlaidEggShita_eval_meorah _ _ v rfl]
        cases v disputeUnlaidEggMeorahBgidin.id <;> exact ⟨rfl, rfl⟩
      · -- hw = true, hh = true, hg = true, ctx = .bdieved
        rw [askUnlaidEggShita_eval_meorah _ _ v rfl]
        cases v disputeUnlaidEggMeorahBgidin.id <;> exact ⟨rfl, rfl⟩
    | flesh | blood | eggFinished | eggUnfinishedYolkOnly =>
      exact ⟨rfl, rfl⟩
  | behemahTehorah _ part sh =>
    cases part <;> cases sh <;> exact ⟨rfl, rfl⟩
  | chayahTehorah part _ =>
    cases part <;> exact ⟨rfl, rfl⟩
  | behemahTemeah _ | dagTahor _ | chagavTahor _ | human _ =>
    exact ⟨rfl, rfl⟩

private theorem classifyMeat_askUnlaidEggShita
    (m : MeatPortion) (ctx : RulingContext) (v : String → Bool) :
    let egg := (askUnlaidEggShita m ctx).eval v
    @classifyMeat egg.1 egg.2 m ctx =
    @classifyMeat ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ m ctx := by
  dsimp only
  rw [← @deriveMeatClass_eq_classifyMeat ((askUnlaidEggShita m ctx).eval v).1 ((askUnlaidEggShita m ctx).eval v).2,
      ← @deriveMeatClass_eq_classifyMeat ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩]
  exact (deriveMeatClass_askUnlaidEggShita m ctx v).1

private theorem deriveMilkClass_askMilkShita (liq : MilkSubstance) (v : String → Bool) :
    let mws := (askMilkShita liq).eval v
    (@deriveMilkClass mws.1 mws.2.1 mws.2.2 liq).1 =
      (@deriveMilkClass ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩ liq).1 ∧
    (@MilkClassDeriv.toDerivationNode mws.1 mws.2.1 mws.2.2 liq _ (@deriveMilkClass mws.1 mws.2.1 mws.2.2 liq).2).anchor =
      (@MilkClassDeriv.toDerivationNode ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩ liq _
        (@deriveMilkClass ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩ liq).2).anchor := by
  dsimp only
  cases liq with
  | liveAnimalMilk src _ | deadAnimalMilk src => cases src <;> exact ⟨rfl, rfl⟩
  | maleAnimalMilk src =>
    cases src with
    | behemahTehorah s sh =>
      rw [askMilkShita_eval_maleMilk]
      cases v disputeMaleAnimalMilk.id <;> exact ⟨rfl, rfl⟩
    | chayahTehorah _ | behemahTemeah | human =>
      exact ⟨rfl, rfl⟩
  | rawWheyNesiuvai =>
    rw [askMilkShita_eval_rawWhey]
    cases v disputeRawWhey.id <;> exact ⟨rfl, rfl⟩
  | stomachMilkTzalul =>
    rw [askMilkShita_eval_stomachMilk]
    cases v disputeLiquidStomachMilk.id <;> exact ⟨rfl, rfl⟩
  | boiledClearWheyWater | stomachMilkKarush | pareveSubstitute =>
    exact ⟨rfl, rfl⟩

private theorem classifyMilk_askMilkShita (liq : MilkSubstance) (v : String → Bool) :
    let mws := (askMilkShita liq).eval v
    @classifyMilk mws.1 mws.2.1 mws.2.2 liq =
    @classifyMilk ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩ liq := by
  dsimp only
  rw [← @deriveMilkClass_eq_classifyMilk ((askMilkShita liq).eval v).1 ((askMilkShita liq).eval v).2.1 ((askMilkShita liq).eval v).2.2,
      ← @deriveMilkClass_eq_classifyMilk ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩]
  exact (deriveMilkClass_askMilkShita liq v).1

private theorem deriveIntrinsic_askShita
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    let mws := (askMilkShita mix.liquid).eval v
    let egg := (askUnlaidEggShita mix.meat mix.ctx).eval v
    let nev := (askNeveilahHanaahShita
      (@classifyMeat egg.1 egg.2 mix.meat mix.ctx)
      (@classifyMilk mws.1 mws.2.1 mws.2.2 mix.liquid) act).eval v
    (@deriveIntrinsic nev mws.1 mws.2.1 mws.2.2 egg.1 egg.2 mix act).1 =
      (@deriveIntrinsic
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ mix act).1 ∧
    (@IntrinsicDeriv.anchor nev mws.1 mws.2.1 mws.2.2 egg.1 egg.2 mix act _
      (@deriveIntrinsic nev mws.1 mws.2.1 mws.2.2 egg.1 egg.2 mix act).2) =
      (@IntrinsicDeriv.anchor
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ mix act _
        (@deriveIntrinsic
          ⟨v disputeNeveilahInMilkHanaah.id⟩
          ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
          ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ mix act).2) := by
  dsimp only
  have ⟨hm1, hm2⟩ := deriveMeatClass_askUnlaidEggShita mix.meat mix.ctx v
  have ⟨hl1, hl2⟩ := deriveMilkClass_askMilkShita mix.liquid v
  have hcm : @classifyMeat ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
      ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix.meat mix.ctx =
      (@deriveMeatClass ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
        ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix.meat mix.ctx).1 :=
    (@deriveMeatClass_eq_classifyMeat ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
      ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix.meat mix.ctx).symm
  have hcl : @classifyMilk ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1 ((askMilkShita mix.liquid).eval v).2.2 mix.liquid =
      (@deriveMilkClass ((askMilkShita mix.liquid).eval v).1
        ((askMilkShita mix.liquid).eval v).2.1 ((askMilkShita mix.liquid).eval v).2.2 mix.liquid).1 :=
    (@deriveMilkClass_eq_classifyMilk ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1 ((askMilkShita mix.liquid).eval v).2.2 mix.liquid).symm
  rw [hcm, hcl]
  unfold deriveIntrinsic
  generalize hdmL : @deriveMeatClass ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
    ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix.meat mix.ctx = dmL at hm1 hm2 ⊢
  generalize hdmR : @deriveMeatClass ⟨v disputeUnlaidEggMeorahBgidin.id⟩
    ⟨v disputeUnlaidEggSoftShell.id⟩ mix.meat mix.ctx = dmR at hm1 hm2 ⊢
  generalize hdlL : @deriveMilkClass ((askMilkShita mix.liquid).eval v).1
    ((askMilkShita mix.liquid).eval v).2.1 ((askMilkShita mix.liquid).eval v).2.2 mix.liquid = dlL at hl1 hl2 ⊢
  generalize hdlR : @deriveMilkClass ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩
    ⟨v disputeLiquidStomachMilk.id⟩ mix.liquid = dlR at hl1 hl2 ⊢
  rcases dmL with ⟨mcL, dmcL⟩; rcases dmR with ⟨mcR, dmcR⟩
  rcases dlL with ⟨mlL, dmlL⟩; rcases dlR with ⟨mlR, dmlR⟩
  dsimp only at hm1 hm2 hl1 hl2 ⊢
  subst hm1; subst hl1
  cases mcL <;> cases mlL
  · -- torahLivestockFlesh, torahMilk
    cases act with
    | cook cm =>
      cases cm <;> simp [isFireCookedAction, IntrinsicDeriv.anchor, torahFireAnchor_eq, hm2, hl2]
    | eat st =>
      cases st with
      | cold => simp [isFireCookedAction, IntrinsicDeriv.anchor]
      | cooked cm =>
        cases cm <;> simp [isFireCookedAction, IntrinsicDeriv.anchor, torahFireAnchor_eq, hm2, hl2]
    | benefit st =>
      cases st with
      | cold => simp [isFireCookedAction, IntrinsicDeriv.anchor]
      | cooked cm =>
        cases cm <;> simp [isFireCookedAction, IntrinsicDeriv.anchor, torahFireAnchor_eq, hm2, hl2]
  · -- torahLivestockFlesh, rabbinicMilk
    cases act <;> simp [IntrinsicDeriv.anchor, hl2]
  · -- torahLivestockFlesh, chayahMilk
    cases act <;> simp [IntrinsicDeriv.anchor]
  · -- torahLivestockFlesh, nonMilk
    simp [IntrinsicDeriv.anchor, hl2]
  · -- neveilahLivestockFlesh, torahMilk
    cases act with
    | cook cm => cases cm <;> simp [IntrinsicDeriv.anchor]
    | eat _   => simp [IntrinsicDeriv.anchor]
    | benefit st =>
      cases st with
      | cold => simp [IntrinsicDeriv.anchor]
      | cooked cm =>
        cases cm with
        | fire =>
          rw [askNeveilahHanaahShita_eval_true]
          cases v disputeNeveilahInMilkHanaah.id <;> exact ⟨rfl, rfl⟩
        | smoked | hotSprings => simp [IntrinsicDeriv.anchor]
  · -- neveilahLivestockFlesh, rabbinicMilk
    cases act <;> simp [IntrinsicDeriv.anchor, hl2]
  · -- neveilahLivestockFlesh, chayahMilk
    cases act <;> simp [IntrinsicDeriv.anchor]
  · -- neveilahLivestockFlesh, nonMilk
    simp [IntrinsicDeriv.anchor, hl2]
  · -- rabbinicMeat, torahMilk
    cases act <;> simp [IntrinsicDeriv.anchor, hm2]
  · -- rabbinicMeat, rabbinicMilk
    cases act <;> simp [IntrinsicDeriv.anchor, hm2]
  · -- rabbinicMeat, chayahMilk
    cases act <;> simp [IntrinsicDeriv.anchor, hm2]
  · -- rabbinicMeat, nonMilk
    simp [IntrinsicDeriv.anchor, hl2]
  · -- excluded, torahMilk
    simp [IntrinsicDeriv.anchor, hm2]
  · -- excluded, rabbinicMilk
    simp [IntrinsicDeriv.anchor, hm2]
  · -- excluded, chayahMilk
    simp [IntrinsicDeriv.anchor, hm2]
  · -- excluded, nonMilk
    simp [IntrinsicDeriv.anchor, hm2]

private theorem resembledTorahDish_ask
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (nevL nevR : NeveilahInMilkHanaahRule) :
    @resembledTorahDish
      nevL
      ⟨if consultsMarisAyinOnTemeah mix act then v disputeMarisAyinOnTemeah.id else false⟩
      ((askMilkShita mix.liquid).eval v).1
      ((askMilkShita mix.liquid).eval v).2.1
      ((askMilkShita mix.liquid).eval v).2.2
      ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
      ((askUnlaidEggShita mix.meat mix.ctx).eval v).2
      mix act =
    @resembledTorahDish
      nevR
      ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩
      ⟨v disputeRawWhey.id⟩
      ⟨v disputeLiquidStomachMilk.id⟩
      ⟨v disputeUnlaidEggMeorahBgidin.id⟩
      ⟨v disputeUnlaidEggSoftShell.id⟩
      mix act := by
  rcases mix with ⟨meat, liq, heker, ctx⟩
  cases ctx with
  | bdieved => rfl
  | lchatchila =>
    have hm := classifyMeat_askUnlaidEggShita meat .lchatchila v
    have hnevEat : ∀ (ml : MilkTier) (st : MixtureState),
        @Seif03a.evalNeveilahAction nevL ml (.eat st) =
        @Seif03a.evalNeveilahAction nevR ml (.eat st) := by
      intro ml st; cases ml <;> rfl
    have hnevCook : ∀ (ml : MilkTier) (cm : CookingMethod),
        @Seif03a.evalNeveilahAction nevL ml (.cook cm) =
        @Seif03a.evalNeveilahAction nevR ml (.cook cm) := by
      intro ml cm; cases ml <;> cases cm <;> rfl
    cases act with
    | benefit _ => cases liq <;> simp [resembledTorahDish]
    | eat st =>
      cases liq with
      | pareveSubstitute =>
        simp only [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk, hm, hnevEat]
      | liveAnimalMilk src _ =>
        cases src <;> simp only [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk, hm, hnevEat]
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src <;> simp [resembledTorahDish]
      | rawWheyNesiuvai | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish]
    | cook cm =>
      cases liq with
      | pareveSubstitute =>
        simp only [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk, hm, hnevCook]
      | rawWheyNesiuvai =>
        rw [askMilkShita_eval_rawWhey]
        cases meat with
        | behemahTemeah p =>
          cases p <;>
            (simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMeatCookLookalike,
                   intrinsicBasarBeChalav, classifyMeat, classifyMilk,
                   Seif02.classifyLivestockFlesh, Seif08.classifyRawWhey] <;> rfl)
        | behemahTehorah _ _ _ | chayahTehorah _ _ | ofTahor _ _
        | dagTahor _ | chagavTahor _ | human _ =>
          simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMeatCookLookalike]
      | boiledClearWheyWater | stomachMilkTzalul | stomachMilkKarush =>
        simp [resembledTorahDish]
      | liveAnimalMilk src _ =>
        cases src with
        | behemahTehorah _ _ =>
          cases meat with
          | behemahTemeah p =>
            cases p <;>
              simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMeatCookLookalike,
                    intrinsicBasarBeChalav, classifyMeat, classifyMilk, Seif02.classifyLivestockFlesh]
          | behemahTehorah _ _ _ | chayahTehorah _ _ | ofTahor _ _
          | dagTahor _ | chagavTahor _ | human _ =>
            simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMeatCookLookalike]
        | behemahTemeah =>
          cases meat with
          | behemahTemeah p =>
            cases p <;>
              simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMilkCookLookalike,
                    intrinsicBasarBeChalav, classifyMeat, classifyMilk,
                    Seif02.classifyLivestockFlesh, Seif03a.classifyExcludedSpeciesMeat]
          | behemahTehorah _ _ _ | chayahTehorah _ _ | ofTahor _ _
          | dagTahor _ | chagavTahor _ | human _ =>
            simp only [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMilkCookLookalike,
                       intrinsicBasarBeChalav, classifyMilk, hm, hnevCook, ↓reduceIte, Bool.false_eq_true]
        | human =>
          simp only [resembledTorahDish, intrinsicBasarBeChalav, classifyMilk, hm, hnevCook]
        | chayahTehorah _ =>
          simp [resembledTorahDish]
      | deadAnimalMilk src | maleAnimalMilk src =>
        cases src with
        | behemahTemeah =>
          cases meat with
          | behemahTemeah p =>
            cases p <;>
              simp [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMilkCookLookalike,
                    intrinsicBasarBeChalav, classifyMeat, classifyMilk,
                    Seif02.classifyLivestockFlesh, Seif03a.classifyExcludedSpeciesMeat]
          | behemahTehorah _ _ _ | chayahTehorah _ _ | ofTahor _ _
          | dagTahor _ | chagavTahor _ | human _ =>
            simp only [resembledTorahDish, consultsMarisAyinOnTemeah, Seif04.evalTemeahMilkCookLookalike,
                       intrinsicBasarBeChalav, classifyMilk, hm, hnevCook, ↓reduceIte, Bool.false_eq_true]
        | behemahTehorah _ _ | chayahTehorah _ | human =>
          simp [resembledTorahDish]

private theorem deriveSiman87_fst_eq
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) :
    (deriveSiman87 mix act).1 =
      match deriveIntrinsic mix act with
      | ⟨.assur tier, di⟩ => .applies .basarBeChalav tier di.anchor.toCitation
      | ⟨.mutar, di⟩ =>
        match resembledTorahDish mix act with
        | none => .notApplicable .basarBeChalav di.anchor.toCitation
        | some (resembled, hekerEff) =>
          match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
          | .mutar =>
            .notApplicable .marisAyin
              ⟨(marisAyinAnchor mix).ref, marisAyinResolvedPrinciple resembled mix.hasHeker hekerEff⟩
          | .assur tier => .applies .marisAyin tier (marisAyinAnchor mix).toCitation := by
  unfold deriveSiman87
  rcases deriveIntrinsic mix act with ⟨r, di⟩
  cases r with
  | assur tier => rfl
  | mutar =>
    dsimp only
    split <;> rename_i hr
    · simp [hr]
    · simp only [hr]
      split <;> rename_i hma <;> simp [hma]

private theorem deriveSiman87StepTree_maris_eval_verdict
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnTemeahRule] [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (di : IntrinsicDeriv mix act .mutar)
    (resembled : Ruling) (hekerEff : Bool)
    (hr : resembledTorahDish mix act = some (resembled, hekerEff))
    (maRule : MarisAyinOnDerabananRule) :
    letI := maRule
    (DisputeTree.eval v (
      match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        DisputeTree.leaf (mkSiman87CertifiedStep (.maris_ayin_resolved di resembled hekerEff hr hma))
      | .assur tier =>
        DisputeTree.leaf (mkSiman87CertifiedStep (.maris_ayin_prohibits di resembled hekerEff tier hr hma)))).verdict =
      match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
      | .mutar =>
        .notApplicable .marisAyin
          ⟨(marisAyinAnchor mix).ref, marisAyinResolvedPrinciple resembled mix.hasHeker hekerEff⟩
      | .assur tier => .applies .marisAyin tier (marisAyinAnchor mix).toCitation := by
  letI := maRule
  split <;> rename_i hma <;> simp [hma, mkSiman87CertifiedStep]

private theorem deriveSiman87StepTree_mutar_eval_verdict
    [NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool)
    (di : IntrinsicDeriv mix act .mutar) (tem : MarisAyinOnTemeahRule) :
    letI := tem
    (DisputeTree.eval v (
      match hr : resembledTorahDish mix act with
      | none =>
        letI : MarisAyinOnDerabananRule := ⟨false⟩
        DisputeTree.leaf (mkSiman87CertifiedStep (.no_maris_ayin di hr))
      | some (resembled, hekerEff) => do
        let maRule ←
          match resembled with
          | .assur .derabanan => do
            let b ← DisputeTree.ask disputeMarisAyinOnDerabanan
            pure (MarisAyinOnDerabananRule.mk b)
          | .assur .doraisa | .mutar =>
            pure (MarisAyinOnDerabananRule.mk false)
        letI := maRule
        match hma : applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
        | .mutar =>
          pure (mkSiman87CertifiedStep (.maris_ayin_resolved di resembled hekerEff hr hma))
        | .assur tier =>
          pure (mkSiman87CertifiedStep (.maris_ayin_prohibits di resembled hekerEff tier hr hma)))).verdict =
      match resembledTorahDish mix act with
      | none => .notApplicable .basarBeChalav di.anchor.toCitation
      | some (resembled, hekerEff) =>
        letI : MarisAyinOnDerabananRule :=
          match resembled with
          | .assur .derabanan => ⟨v disputeMarisAyinOnDerabanan.id⟩
          | .assur .doraisa | .mutar => ⟨false⟩
        match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
        | .mutar =>
          .notApplicable .marisAyin
            ⟨(marisAyinAnchor mix).ref, marisAyinResolvedPrinciple resembled mix.hasHeker hekerEff⟩
        | .assur tier => .applies .marisAyin tier (marisAyinAnchor mix).toCitation := by
  letI := tem
  split
  · rename_i hr; simp [hr, mkSiman87CertifiedStep]
  · rename_i resembled hekerEff hr
    simp only [hr]
    cases resembled with
    | mutar =>
      simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_leaf]
      exact deriveSiman87StepTree_maris_eval_verdict mix act v di .mutar hekerEff hr ⟨false⟩
    | assur t =>
      cases t with
      | doraisa =>
        simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_leaf]
        exact deriveSiman87StepTree_maris_eval_verdict mix act v di (.assur .doraisa) hekerEff hr ⟨false⟩
      | derabanan =>
        simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind, DisputeTree.eval_ask, DisputeTree.eval_leaf]
        exact deriveSiman87StepTree_maris_eval_verdict mix act v di (.assur .derabanan) hekerEff hr ⟨v disputeMarisAyinOnDerabanan.id⟩

private theorem deriveSiman87StepTree_eval_verdict_eq
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    ((deriveSiman87StepTree mix act).eval v).verdict =
      let mws := (askMilkShita mix.liquid).eval v
      let egg := (askUnlaidEggShita mix.meat mix.ctx).eval v
      letI := mws.1; letI := mws.2.1; letI := mws.2.2; letI := egg.1; letI := egg.2
      let nev := (askNeveilahHanaahShita (classifyMeat mix.meat mix.ctx) (classifyMilk mix.liquid) act).eval v
      letI := nev
      match deriveIntrinsic mix act with
      | ⟨.assur tier, di⟩ => .applies .basarBeChalav tier di.anchor.toCitation
      | ⟨.mutar, di⟩ =>
        let tem : MarisAyinOnTemeahRule :=
          ⟨if consultsMarisAyinOnTemeah mix act then v disputeMarisAyinOnTemeah.id else false⟩
        letI := tem
        match resembledTorahDish mix act with
        | none => .notApplicable .basarBeChalav di.anchor.toCitation
        | some (resembled, hekerEff) =>
          let maRule : MarisAyinOnDerabananRule :=
            match resembled with
            | .assur .derabanan => ⟨v disputeMarisAyinOnDerabanan.id⟩
            | .assur .doraisa | .mutar => ⟨false⟩
          letI := maRule
          match applyMarisAyin .mutar (some resembled) mix.hasHeker hekerEff with
          | .mutar =>
            .notApplicable .marisAyin
              ⟨(marisAyinAnchor mix).ref, marisAyinResolvedPrinciple resembled mix.hasHeker hekerEff⟩
          | .assur tier => .applies .marisAyin tier (marisAyinAnchor mix).toCitation := by
  unfold deriveSiman87StepTree
  simp only [Bind.bind, Pure.pure, DisputeTree.eval_bind]
  let mws := (askMilkShita mix.liquid).eval v
  let egg := (askUnlaidEggShita mix.meat mix.ctx).eval v
  letI := mws.1; letI := mws.2.1; letI := mws.2.2; letI := egg.1; letI := egg.2
  let nev := (askNeveilahHanaahShita (classifyMeat mix.meat mix.ctx) (classifyMilk mix.liquid) act).eval v
  letI := nev
  rcases deriveIntrinsic mix act with ⟨r, di⟩
  cases r with
  | assur tier => rfl
  | mutar =>
    cases htem : consultsMarisAyinOnTemeah mix act
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_leaf]
      exact deriveSiman87StepTree_mutar_eval_verdict mix act v di ⟨false⟩
    · simp only [↓reduceIte, DisputeTree.eval_bind, DisputeTree.eval_ask, DisputeTree.eval_leaf]
      exact deriveSiman87StepTree_mutar_eval_verdict mix act v di ⟨v disputeMarisAyinOnTemeah.id⟩

/-- **Exact Trace Equivalence Theorem (`Siman87`):**
Evaluating `evalBasarBeChalavVerdictTree mix act` under ANY valuation `v` yields
the EXACT same `ScopedVerdict` as `evalBasarBeChalavVerdict mix act` under the
corresponding 8 typeclass instances! -/
theorem evalBasarBeChalavVerdictTree_eval
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    (evalBasarBeChalavVerdictTree mix act).eval v =
      @evalBasarBeChalavVerdict
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩
        ⟨v disputeUnlaidEggSoftShell.id⟩
        mix act := by
  unfold evalBasarBeChalavVerdictTree evalBasarBeChalavVerdict
  rw [DisputeTree.eval_map, deriveSiman87StepTree_eval_verdict_eq,
      @deriveSiman87_fst_eq
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnDerabanan.id⟩ ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩]
  dsimp only
  have ⟨hi1, hi2⟩ := deriveIntrinsic_askShita mix act v
  generalize hdiL : @deriveIntrinsic
    ((askNeveilahHanaahShita
      (@classifyMeat ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
        ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix.meat mix.ctx)
      (@classifyMilk ((askMilkShita mix.liquid).eval v).1
        ((askMilkShita mix.liquid).eval v).2.1 ((askMilkShita mix.liquid).eval v).2.2 mix.liquid) act).eval v)
    ((askMilkShita mix.liquid).eval v).1
    ((askMilkShita mix.liquid).eval v).2.1
    ((askMilkShita mix.liquid).eval v).2.2
    ((askUnlaidEggShita mix.meat mix.ctx).eval v).1
    ((askUnlaidEggShita mix.meat mix.ctx).eval v).2 mix act = diL at hi1 hi2 ⊢
  generalize hdiR : @deriveIntrinsic
    ⟨v disputeNeveilahInMilkHanaah.id⟩
    ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
    ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ mix act = diR at hi1 hi2 ⊢
  rcases diL with ⟨rL, dL⟩
  rcases diR with ⟨rR, dR⟩
  dsimp only at hi1 hi2
  subst hi1
  cases rL with
  | assur tier => simp [hi2]
  | mutar =>
    rw [resembledTorahDish_ask mix act v _ ⟨v disputeNeveilahInMilkHanaah.id⟩]
    cases hr : @resembledTorahDish
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩ ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩ ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩
        mix act with
    | none => simp [hi2]
    | some val =>
      rcases val with ⟨resembled, hekerEff⟩
      cases resembled with
      | mutar => simp [applyMarisAyin]
      | assur t =>
        cases t with
        | doraisa =>
          cases mix.hasHeker <;> cases hekerEff <;> simp [applyMarisAyin]
        | derabanan => rfl

/-- **Certified Trace-Equivalence Theorem:** Evaluating `deriveSiman87StepTree` under
ANY valuation `v` yields the EXACT same floor ruling AND no spurious `PosekBoundary`
compared to `evalBasarBeChalavVerdict` under `v`. -/
theorem deriveSiman87StepTree_eval_floorRuling
    (mix : FoodMixture) (act : MixtureAction) (v : String → Bool) :
    ((deriveSiman87StepTree mix act).eval v).verdict.floorRuling =
      (@evalBasarBeChalavVerdict
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩
        ⟨v disputeUnlaidEggSoftShell.id⟩
        mix act).floorRuling ∧
    (∀ iss f q c, ((deriveSiman87StepTree mix act).eval v).verdict ≠ .needsPosek iss f q c) := by
  have heq : ((deriveSiman87StepTree mix act).eval v).verdict =
      @evalBasarBeChalavVerdict
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnDerabanan.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩
        ⟨v disputeMaleAnimalMilk.id⟩
        ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩
        ⟨v disputeUnlaidEggMeorahBgidin.id⟩
        ⟨v disputeUnlaidEggSoftShell.id⟩
        mix act := by
    have h := evalBasarBeChalavVerdictTree_eval mix act v
    unfold evalBasarBeChalavVerdictTree at h
    rw [DisputeTree.eval_map] at h
    exact h
  constructor
  · exact congrArg ScopedVerdict.floorRuling heq
  · intro iss f q c
    rw [heq]
    unfold evalBasarBeChalavVerdict
    rw [@deriveSiman87_fst_eq
      ⟨v disputeNeveilahInMilkHanaah.id⟩
      ⟨v disputeMarisAyinOnDerabanan.id⟩ ⟨v disputeMarisAyinOnTemeah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
      ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩]
    rcases @deriveIntrinsic
      ⟨v disputeNeveilahInMilkHanaah.id⟩
      ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩ ⟨v disputeLiquidStomachMilk.id⟩
      ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩ mix act with ⟨r, di⟩
    cases r with
    | assur tier => simp
    | mutar =>
      dsimp only
      cases @resembledTorahDish
        ⟨v disputeNeveilahInMilkHanaah.id⟩
        ⟨v disputeMarisAyinOnTemeah.id⟩ ⟨v disputeMaleAnimalMilk.id⟩ ⟨v disputeRawWhey.id⟩
        ⟨v disputeLiquidStomachMilk.id⟩ ⟨v disputeUnlaidEggMeorahBgidin.id⟩ ⟨v disputeUnlaidEggSoftShell.id⟩
        mix act with
      | none => simp
      | some val =>
        rcases val with ⟨resembled, hekerEff⟩
        dsimp only
        split <;> simp

theorem evalFullPsakTree_eval_outcomeKey
    (s : Shita87) (mix : FoodMixture) (act : MixtureAction) :
    ((evalFullPsakTree mix act).eval s.toValuation).outcomeKey =
    (evalFullPsakWithShita s mix act).outcomeKey := by
  rcases s with ⟨⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩, ⟨b6⟩, ⟨b7⟩, ⟨b8⟩⟩
  unfold evalFullPsakTree evalFullPsakWithShita evalFullPsak
  rw [combineVerdictTrees_eval_outcomeKey]
  have h1 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMarisAyinOnDerabanan.id = b1 := rfl
  have h2 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMarisAyinOnTemeah.id = b2 := rfl
  have h3 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMaleAnimalMilk.id = b3 := rfl
  have h4 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeRawWhey.id = b4 := rfl
  have h5 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeLiquidStomachMilk.id = b5 := rfl
  have h6 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeUnlaidEggMeorahBgidin.id = b6 := rfl
  have h7 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeUnlaidEggSoftShell.id = b7 := rfl
  have h8 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeNeveilahInMilkHanaah.id = b8 := rfl
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
             Function.comp_def, DisputeTree.eval_leaf, List.map_id',
             evalBasarBeChalavVerdictTree_eval]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-- **Universal *L'Kuli Alma* Soundness Theorem (Outcome & Boundaries):**
Whenever `evalResolution mix act` is *L'Kuli Alma* (`isKuliAlma = true`),
both `ruling` AND `posekBoundaries` (`outcomeKey`) are mathematically guaranteed
to be IDENTICAL across EVERY possible *shita* configuration `s1, s2 : Shita87`
— proved in 3 lines via `DisputeTree` without enumerating $2^8$ configs! -/
theorem evalResolution_kuliAlma_universal_outcome
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).outcomeKey =
    (evalFullPsakWithShita s2 mix act).outcomeKey := by
  rw [← evalFullPsakTree_eval_outcomeKey s1 mix act,
      ← evalFullPsakTree_eval_outcomeKey s2 mix act]
  exact DisputeTree.toResolution_kuliAlma_universal_outcome
    (evalFullPsakTree mix act) h_kuli s1.toValuation s2.toValuation

/-- **Universal *L'Kuli Alma* Soundness Theorem:**
Whenever `evalResolution mix act` is *L'Kuli Alma* (`isKuliAlma = true`),
the ruling is mathematically guaranteed to be IDENTICAL across EVERY possible
*shita* configuration `s1, s2 : Shita87` — not just a sample of named *Poskim*! -/
theorem evalResolution_kuliAlma_universal
    (mix : FoodMixture) (act : MixtureAction)
    (h_kuli : (evalResolution mix act).isKuliAlma = true)
    (s1 s2 : Shita87) :
    (evalFullPsakWithShita s1 mix act).ruling =
    (evalFullPsakWithShita s2 mix act).ruling :=
  congrArg Prod.fst (evalResolution_kuliAlma_universal_outcome mix act h_kuli s1 s2)

/-- **Zero-Empty-Citations Invariant (PR #5 Audit #9):**
Every leaf / position of `evalResolution mix act` (`(evalFullPsakTree mix act).toResolution`)
carries at least one citation receipt (`p.result.receipts ≠ []`). -/
theorem evalResolution_nonempty_receipts
    (mix : FoodMixture) (act : MixtureAction) :
    ∀ p ∈ (evalResolution mix act).positions, p.result.receipts ≠ [] := by
  unfold evalResolution evalFullPsakTree
  apply combineVerdictTrees_nonempty_receipts
  simp [evalBasicKashrus]

/-- Multi-issur proof-carrying `DisputeTree CertifiedPsak` combining `BasicKashrus` + `Siman87`. -/
def evalSiman87CertifiedTree (mix : FoodMixture) (act : MixtureAction) :
    DisputeTree CertifiedPsak :=
  combineCertifiedTrees
    ((deriveBasicKashrusSteps mix act).map DisputeTree.leaf ++ [deriveSiman87StepTree mix act])

/-- **End-to-End Receipt-Tree Equivalence Theorem (`Siman87`):**
For EVERY `Shita87`, `FoodMixture`, and `MixtureAction`, the simplified proof-carrying
tree `evalSiman87CertifiedTree` produces the EXACT same `ruling` as `evalFullPsakWithShita`. -/
theorem evalSiman87CertifiedTree_eval_ruling
    (s : Shita87) (mix : FoodMixture) (act : MixtureAction) :
    (((evalSiman87CertifiedTree mix act).simplifyCertified).eval s.toValuation).result.ruling =
    (evalFullPsakWithShita s mix act).ruling := by
  have h1 := congrArg Prod.fst
    (DisputeTree.simplifyCertified_eval_outcomeKey s.toValuation (evalSiman87CertifiedTree mix act))
  dsimp only [CertifiedPsak.outcomeKey] at h1
  rw [h1]
  unfold evalSiman87CertifiedTree
  have h2 := congrArg Prod.fst
    (combineCertifiedTrees_eval_outcomeKey s.toValuation
      ((deriveBasicKashrusSteps mix act).map DisputeTree.leaf ++ [deriveSiman87StepTree mix act]))
  dsimp only [CertifiedPsak.outcomeKey] at h2
  rw [h2, combineCertifiedSteps_result_eq_combineVerdicts]
  rcases s with ⟨⟨b1⟩, ⟨b2⟩, ⟨b3⟩, ⟨b4⟩, ⟨b5⟩, ⟨b6⟩, ⟨b7⟩, ⟨b8⟩⟩
  unfold evalFullPsakWithShita evalFullPsak evalBasicKashrus deriveBasicKashrusSteps
  simp only [List.map_cons, List.map_nil,
             DisputeTree.eval_leaf, List.cons_append, List.nil_append,
             combineVerdicts, List.foldl_cons, List.foldl_nil, combineStep,
             deriveMeatBasicKashrus_eq_eval, deriveMilkBasicKashrus_eq_eval]
  have hstep := (deriveSiman87StepTree_eval_floorRuling mix act
    (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation).1
  have hv1 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMarisAyinOnDerabanan.id = b1 := rfl
  have hv2 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMarisAyinOnTemeah.id = b2 := rfl
  have hv3 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeMaleAnimalMilk.id = b3 := rfl
  have hv4 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeRawWhey.id = b4 := rfl
  have hv5 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeLiquidStomachMilk.id = b5 := rfl
  have hv6 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeUnlaidEggMeorahBgidin.id = b6 := rfl
  have hv7 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeUnlaidEggSoftShell.id = b7 := rfl
  have hv8 : (Shita87.mk ⟨b1⟩ ⟨b2⟩ ⟨b3⟩ ⟨b4⟩ ⟨b5⟩ ⟨b6⟩ ⟨b7⟩ ⟨b8⟩).toValuation disputeNeveilahInMilkHanaah.id = b8 := rfl
  rw [hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] at hstep
  rw [hstep]

/-- **Primary Receipt API (Siman 87:1–9 + `BasicKashrus`):**
Produces a complete 4-part `PsakReceipt` with constructive proof trees, fine-grained
`ProhibitionSeverity` rungs, all active *shemos issur*, and explicit TCB/scope boundaries. -/
def evalSiman87Receipt (title : String) (mix : FoodMixture) (act : MixtureAction) : PsakReceipt :=
  let tree := (evalSiman87CertifiedTree mix act).simplifyCertified
  { schemaVersion := 1
    title := title
    scenarioFacts := mix.toScenarioFacts act
    checkedDomains := siman87CheckedDomains
    uncheckedDomains := siman87UncheckedDomains
    assumedMetzius := siman87AssumedMetzius
    taintReasons := []
    positions := tree.toCertifiedPositions [] }

/-! ## 5. Structural & Halachic Verification Theorems -/

/-- **Safety Theorem (Fixes v1 Pork-in-Milk Bug!):**
For ANY combination of all 8 halachic rule typeclasses, eating pork cooked in
kosher milk is ALWAYS `ASSUR (D'Oraisa)` under `evalFullPsak` — even though
*Basar B'Chalav* itself is `.notApplicable`! Meanwhile, deriving *hana'ah* from
it is `MUTAR` (SA YD 87:3). -/
theorem pork_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (s : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .maachalosAsuros Siman79.anchorYD79NonKosherFlesh.toCitation
    simp [evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
          MeatBasicOutcome.toScopedVerdict, Siman66.isBloodPortion, Siman79.evalFleshEating,
          Siman79.Seif01.evalFleshEating, Siman79.FleshEatingOutcome.toScopedVerdict, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
            MeatBasicOutcome.toScopedVerdict, evalMilkBasicKashrus,
            Siman81.evalMilkBasicKashrus, Siman81.evalMilkBasicKashrusOutcome,
            Siman81.MilkBasicOutcome.toScopedVerdict,
            evalBasarBeChalavVerdict, deriveSiman87, deriveIntrinsic, deriveMeatClass,
            deriveMilkClass, resembledTorahDish, combineVerdicts, Ruling.combine,
            ScopedVerdict.floorRuling, mix]

/-- **Safety Theorem (Fixes v1 Blood-in-Milk Bug!):**
Eating beef blood cooked in kosher milk is ALWAYS `ASSUR (D'Oraisa)` (Kares,
from *Dam*), while deriving *hana'ah* is `MUTAR` (SA YD 87:6). -/
theorem blood_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (s1 s2 : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨.behemahTehorah s1 .blood .kosher, .liveAnimalMilk (.behemahTehorah s2) mom, heker, ctx⟩
    (evalFullPsak mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsak mix (.benefit (.cooked .fire))).ruling = .mutar := by
  intro mix
  constructor
  · apply combineVerdicts_preserves_doraisa _ .dam Siman66.anchorYD66TorahDam.toCitation
    cases s1 <;>
      simp [evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
            MeatBasicOutcome.toScopedVerdict, Siman66.isBloodPortion, Siman66.evalBloodEating,
            Siman66.BloodEatingOutcome.toScopedVerdict, mix]
  · cases ctx <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
            MeatBasicOutcome.toScopedVerdict, evalMilkBasicKashrus,
            Siman81.evalMilkBasicKashrus, Siman81.evalMilkBasicKashrusOutcome,
            Siman81.MilkBasicOutcome.toScopedVerdict,
            evalBasarBeChalavVerdict, deriveSiman87, deriveIntrinsic, deriveMeatClass,
            deriveMilkClass, resembledTorahDish, combineVerdicts, Ruling.combine,
            ScopedVerdict.floorRuling, mix]

/-- **Rema 87:1 Universal Invariant:**
Across EVERY possible `FoodMixture`, `MixtureState`, and *machlokes* setting (including
*neveilah* cooked in milk under Chasam Sofer!), whenever a mixture was NOT produced by
a *Basar B'Chalav D'Oraisa* cooking (e.g., cold, non-fire, Rabbinic meat/milk, or excluded
species), deriving *hana'ah* from it is ALWAYS permitted (`intrinsicBasarBeChalav mix (.benefit st) = .mutar`). -/
theorem rema_87_1_non_doraisa_permitted_in_hanaah
    [NeveilahInMilkHanaahRule]
    [MaleAnimalMilkRule] [RawWheyRule] [LiquidStomachMilkRule]
    [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) (st : MixtureState)
    (h_not_doraisa : match st with
      | .cold => True
      | .cooked cm => intrinsicBasarBeChalav mix (.cook cm) ≠ .assur .doraisa) :
    intrinsicBasarBeChalav mix (.benefit st) = .mutar := by
  unfold intrinsicBasarBeChalav Seif01.evalTorahLivestockAction
         Seif01.evalRabbinicMeatAction Seif03a.evalNeveilahAction at *
  cases hm : classifyMeat mix.meat mix.ctx <;> cases hl : classifyMilk mix.liquid <;>
    simp only [hm, hl] at * <;>
    cases st with
    | cold => rfl
    | cooked m =>
      cases m <;> first | rfl | exact False.elim (h_not_doraisa rfl)

/-- **87:2 Livestock & Mother's Milk Invariance:**
Cattle, sheep, goat, and whether milk is from the animal's own mother never alter
the *Basar B'Chalav* ruling. -/
theorem seif_87_2_invariance
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (s1 s2 s3 s4 : KosherLivestock)
    (heker : Bool) (ctx : RulingContext) (act : MixtureAction) :
    evalBasarBeChalavRuling ⟨.behemahTehorah s1 .flesh .kosher, .liveAnimalMilk (.behemahTehorah s3) true, heker, ctx⟩ act =
    evalBasarBeChalavRuling ⟨.behemahTehorah s2 .flesh .kosher, .liveAnimalMilk (.behemahTehorah s4) false, heker, ctx⟩ act := by
  cases ctx <;> cases act <;>
    simp [evalBasarBeChalavRuling, intrinsicBasarBeChalav, Seif01.evalTorahLivestockAction,
          classifyMeat, classifyMilk, Seif02.classifyLivestockFlesh,
          Seif02.classifyLivestockLiveMilk, resembledTorahDish, Seif04.evalTemeahMeatCookLookalike]

/-- **87:3 & 87:4 Spectrum Check (*Shach* s.k. 7):**
Cooking beef in non-kosher milk *l'chatchila*: permitted by `[rambamRif, mechaber, tosafosRosh, shach]`,
forbidden only by `rema`; *b'dieved* all 5 permit; cooking poultry in non-kosher milk
is permitted by all 5! -/
theorem seif_87_3_vs_rema_87_4_spectrum (s : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s .flesh .kosher, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .shach] ∧
    poskimWhoPermit ⟨.behemahTehorah s .flesh .kosher, .liveAnimalMilk .behemahTemeah false, false, .bdieved⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] ∧
    poskimWhoPermit ⟨.ofTahor .flesh .kosher, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] := by
  cases s <;> decide

/-- **Rambam (MA 9:6; Kerisus 3:4) / Dagul Merevava / Aruch HaShulchan (87:12) vs. Chasam Sofer (YD 92) / Kanfei Yonah / Rashba:**
Non-kosher-slaughtered (*neveilah*) OR *treifah* kosher livestock cooked in kosher cow milk:
- **Cooking over fire:** `ASSUR (D'Oraisa — Lav)` *L'Kuli Alma* (0 disputes, Rambam MA 9:6 `"לוקה על בשולו"`).
- **Eating:** `ASSUR (D'Oraisa — Lav)` *L'Kuli Alma* (0 disputes, via `Siman79` *Neveilah* Devarim 14:21 / *Treifah* Shemos 22:30; *Basar B'Chalav* lashes do not add per *ein issur chal al issur*).
- **Deriving *hana'ah* after fire-cooking:** Clean 2-position split on `disputeNeveilahInMilkHanaah`:
  Rambam / Dagul Merevava / Aruch HaShulchan (`MUTAR`) vs. Chasam Sofer / Kanfei Yonah / Rashba (`ASSUR D'Oraisa`)! -/
theorem seif_87_3_neveilah_in_milk_cook_eat_and_hanaah_machlokes
    (s1 s2 : KosherLivestock) (sh : ShechitaStatus) (h_sh : sh = .neveilah ∨ sh = .treifah)
    (mom : Bool) (ctx : RulingContext) :
    let mix : FoodMixture :=
      ⟨.behemahTehorah s1 .flesh sh, .liveAnimalMilk (.behemahTehorah s2) mom, false, ctx⟩
    (evalResolution mix (.cook .fire)).isKuliAlma = true ∧
    (evalFullPsakForPosek .mechaber mix (.cook .fire)).ruling = .assur .doraisa ∧
    (evalFullPsakForPosek .rema mix (.cook .fire)).ruling = .assur .doraisa ∧
    (evalResolution mix (.eat (.cooked .fire))).isKuliAlma = true ∧
    (evalFullPsakForPosek .mechaber mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsakForPosek .rema mix (.eat (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsakForPosek .rambamRif mix (.benefit (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .mechaber mix (.benefit (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .tosafosRosh mix (.benefit (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsakForPosek .rema mix (.benefit (.cooked .fire))).ruling = .assur .doraisa ∧
    (evalFullPsakForPosek .shach mix (.benefit (.cooked .fire))).ruling = .assur .doraisa ∧
    poskimWhoPermit mix (.benefit (.cooked .fire)) = [.rambamRif, .mechaber] ∧
    (evalResolution mix (.benefit (.cooked .fire))).activeDisputes = [disputeNeveilahInMilkHanaah] := by
  rcases h_sh with rfl | rfl <;>
    cases s1 <;> cases s2 <;> cases mom <;> cases ctx <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **87:3 Rema Almond Milk Cold, Cooked & Cooking + 87:4 Human Milk + Heker Fix (PR #5 Audit #7):**
Cooking or eating fire-cooked kosher livestock with almond milk requires a visible *Heker* under Rema,
whereas eating COLD kosher livestock with almond milk resembles only a *D'Rabbanan* prohibition
(`MUTAR` under Rema *Ein Mar'is Ayin b'Derabanan*, `ASSUR D'Rabbanan` under Shach YD 87:6). -/
theorem seif_87_3_and_4_maris_ayin_fixes (s : KosherLivestock) :
    let beefAlmondNoHeker : FoodMixture := ⟨.behemahTehorah s .flesh .kosher, .pareveSubstitute, false, .lchatchila⟩
    let beefAlmondHeker   : FoodMixture := ⟨.behemahTehorah s .flesh .kosher, .pareveSubstitute, true, .lchatchila⟩
    let chickenAlmond     : FoodMixture := ⟨.ofTahor .flesh .kosher, .pareveSubstitute, false, .lchatchila⟩
    let beefHumanHeker    : FoodMixture := ⟨.behemahTehorah s .flesh .kosher, .liveAnimalMilk .human false, true, .lchatchila⟩
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.cook .fire)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.cook .fire)).ruling = .mutar ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondNoHeker (.eat .cold)).ruling = .mutar ∧
    (evalFullPsakForPosek .shach beefAlmondNoHeker (.eat .cold)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema beefAlmondHeker (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema chickenAlmond (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema beefHumanHeker (.cook .fire)).ruling = .assur .derabanan := by
  cases s <;> decide

/-- **PR #5 Audit #7 Regression (Cold Beef + Almond Milk — Shach YD 87:6 vs. Rema YD 87:3):**
Eating COLD kosher livestock flesh with almond milk (no visible *Heker*) resembles a
*D'Rabbanan* prohibition (cold meat + milk, SA YD 87:1) — NOT fire-cooked *D'Oraisa*!
- **Shach (YD 87:6, `marisOnDerabanan = true`):** `ASSUR (D'Rabbanan)` (*Mar'is Ayin*).
- **Rema (YD 87:3, `marisOnDerabanan = false`):** `MUTAR` (*Ein Mar'is Ayin b'Derabanan*).
- With a visible *Heker* (`hasHeker = true`): BOTH permit (`MUTAR`).
- `evalResolution` isolates `[disputeMarisAyinOnDerabanan]`. -/
theorem cold_beef_almond_milk_shach_vs_rema (s : KosherLivestock) :
    let coldNoHeker : FoodMixture := ⟨.behemahTehorah s .flesh .kosher, .pareveSubstitute, false, .lchatchila⟩
    let coldHeker   : FoodMixture := ⟨.behemahTehorah s .flesh .kosher, .pareveSubstitute, true, .lchatchila⟩
    (evalFullPsakForPosek .shach coldNoHeker (.eat .cold)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema coldNoHeker (.eat .cold)).ruling = .mutar ∧
    (evalFullPsakForPosek .shach coldHeker (.eat .cold)).ruling = .mutar ∧
    (evalFullPsakForPosek .rema coldHeker (.eat .cold)).ruling = .mutar ∧
    poskimWhoPermit coldNoHeker (.eat .cold) = [.rambamRif, .mechaber, .tosafosRosh, .rema] ∧
    poskimWhoForbid coldNoHeker (.eat .cold) = [.shach] ∧
    (evalResolution coldNoHeker (.eat .cold)).activeDisputes = [disputeMarisAyinOnDerabanan] := by
  cases s <;> decide

/-- **Round-2 Audit Regression (Rema YD 87:4 — Pork or Non-Kosher Fetus Cooked in Pig Milk):**
Cooking non-kosher mammal flesh or *shalil* fetus in non-kosher milk *l'chatchila* visually
resembles cooking kosher beef in cow milk (`ASSUR D'Rabbanan` under Rema YD 87:4, `MUTAR`
under Mechaber YD 87:3) — swapping BOTH visual sides rather than returning `MUTAR`! -/
theorem pork_in_pig_milk_rema_87_4_assur :
    let porkInPigMilk : FoodMixture :=
      ⟨.behemahTemeah .flesh, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩
    let fetusInPigMilk : FoodMixture :=
      ⟨.behemahTemeah .shalilFetus, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩
    (evalFullPsakForPosek .rema porkInPigMilk (.cook .fire)).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .mechaber porkInPigMilk (.cook .fire)).ruling = .mutar ∧
    (evalFullPsakForPosek .rema fetusInPigMilk (.cook .fire)).ruling = .assur .derabanan := by
  decide

/-- **87:5 Unfinished Egg Consistency:**
Unfinished yolk-only egg is NOT stricter than chicken itself for cooking (`.cook` is `.mutar`),
is `.assur .derabanan` to eat with milk, and requires NO wait before dairy. -/
theorem seif_87_5_poultry_eggs_consistent (s : KosherLivestock) (mom : Bool) :
    let finishedEgg   : FoodMixture := ⟨.ofTahor .eggFinished .kosher, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    let unfinishedEgg : FoodMixture := ⟨.ofTahor .eggUnfinishedYolkOnly .kosher, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    (evalFullPsakForPosek .rema finishedEgg (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .rema unfinishedEgg (.cook .fire)).ruling = .mutar ∧
    requiresWaitBeforeDairy (.ofTahor .eggUnfinishedYolkOnly .kosher) = false ∧
    requiresWaitBeforeDairy (.ofTahor .flesh .kosher) = true := by
  cases s <;> cases mom <;> decide

/-- **SA YD 87:5 Yolk-Only Unlaid Egg (*L'Kuli Alma*):**
An unlaid egg with yolk only (`hasWhite = false`) eaten with cow milk is `ASSUR (D'Rabbanan)`
*L'Kuli Alma* across EVERY `Shita87`, shell/attachment state, and `RulingContext` (0 branches, no wait). -/
theorem seif_87_5_unlaid_yolk_only_assur_kuli_alma
    (shita : Shita87) (s : KosherLivestock) (hh hg mom heker : Bool) (ctx : RulingContext) (st : MixtureState) :
    let egg : UnlaidEggState := { hasWhite := false, hasHardShell := hh, attachedToGidin := hg }
    let mix : FoodMixture := ⟨.ofTahor (.eggUnlaid egg) .kosher, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsakWithShita shita mix (.eat st)).ruling = .assur .derabanan ∧
    (evalResolution mix (.eat st)).isKuliAlma = true ∧
    (evalFullPsakTree mix (.eat st)).branchCount = 0 ∧
    requiresWaitBeforeDairy (.ofTahor (.eggUnlaid egg) .kosher) = false := by
  intro egg mix
  have h_kuli : (evalResolution mix (.eat st)).isKuliAlma = true := by
    cases s <;> cases hh <;> cases hg <;> cases mom <;> cases heker <;> cases ctx <;> cases st with
    | cold => decide
    | cooked cm => cases cm <;> decide
  refine ⟨?_, h_kuli, ?_, rfl⟩
  · rw [evalResolution_kuliAlma_universal mix (.eat st) h_kuli shita NamedPosek.rema.shita87]
    cases s <;> cases hh <;> cases hg <;> cases mom <;> cases heker <;> cases ctx <;> cases st with
    | cold => decide
    | cooked cm => cases cm <;> decide
  · cases s <;> cases hh <;> cases hg <;> cases mom <;> cases heker <;> cases ctx <;> cases st with
    | cold => decide
    | cooked cm => cases cm <;> decide

/-- **SA YD 87:5 vs. Shach (s.k. 10) & Taz/Maharshal (s.k. 6) `מעורה בגידין` Machlokes:**
An unlaid egg with complete white + yolk still attached to the hen's sinews (`attachedToGidin = true`)
eaten with cow milk splits cleanly on `disputeUnlaidEggMeorahBgidin` (both *l'chatchila* AND *b'dieved*):
- **Mechaber (SA YD 87:5):** `MUTAR` (`"אף על פי שהיא מעורה בגידים -- הרי זה גמורה ומותר לאכלה בחלב"`)
- **Shach (s.k. 10) & Taz/Maharshal (s.k. 6) (`ShitaRema`, `ShitaShach`):** `ASSUR (D'Rabbanan)` (even *b'dieved*)
- Requires NO wait before dairy (`requiresWaitBeforeDairy = false`). -/
theorem seif_87_5_meorah_bgidin_machlokes_mechaber_vs_shach_taz
    (s : KosherLivestock) (hh mom : Bool) (ctx : RulingContext) :
    let egg : UnlaidEggState := { hasWhite := true, hasHardShell := hh, attachedToGidin := true }
    let mix : FoodMixture := ⟨.ofTahor (.eggUnlaid egg) .kosher, .liveAnimalMilk (.behemahTehorah s) mom, false, ctx⟩
    (evalFullPsakForPosek .mechaber mix (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema mix (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .shach mix (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    poskimWhoPermit mix (.eat (.cooked .fire)) = [.rambamRif, .mechaber, .tosafosRosh] ∧
    (evalResolution mix (.eat (.cooked .fire))).activeDisputes = [disputeUnlaidEggMeorahBgidin] ∧
    requiresWaitBeforeDairy (.ofTahor (.eggUnlaid egg) .kosher) = false := by
  cases s <;> cases hh <;> cases mom <;> cases ctx <;> decide

/-- **SA YD 87:5 vs. Shach (s.k. 10) Detached Soft-Shelled Unlaid Egg Machlokes:**
A detached unlaid egg with white + yolk (`hasWhite = true, attachedToGidin = false`)
but NO hard shell (`hasHardShell = false`):
- *L'Chatchila*: splits Mechaber / Rambam / Tosafos (`MUTAR`) vs. Shach/Ashkenaz (`ASSUR D'Rabbanan`),
  with `activeDisputes = [disputeUnlaidEggSoftShell]`.
- *B'Dieved*: collapses to `MUTAR` *L'Kuli Alma* across ALL `Shita87` (0 branches, per SA & Shach YD 87:5)! -/
theorem seif_87_5_soft_shell_detached_machlokes_mechaber_vs_shach
    (s : KosherLivestock) (mom : Bool) (shita : Shita87) :
    let softEgg : UnlaidEggState := { hasWhite := true, hasHardShell := false, attachedToGidin := false }
    let mixLchatchila : FoodMixture := ⟨.ofTahor (.eggUnlaid softEgg) .kosher, .liveAnimalMilk (.behemahTehorah s) mom, false, .lchatchila⟩
    let mixBdieved    : FoodMixture := ⟨.ofTahor (.eggUnlaid softEgg) .kosher, .liveAnimalMilk (.behemahTehorah s) mom, false, .bdieved⟩
    (evalFullPsakForPosek .mechaber mixLchatchila (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalFullPsakForPosek .rema mixLchatchila (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    (evalFullPsakForPosek .shach mixLchatchila (.eat (.cooked .fire))).ruling = .assur .derabanan ∧
    poskimWhoPermit mixLchatchila (.eat (.cooked .fire)) = [.rambamRif, .mechaber, .tosafosRosh] ∧
    (evalResolution mixLchatchila (.eat (.cooked .fire))).activeDisputes = [disputeUnlaidEggSoftShell] ∧
    (evalFullPsakWithShita shita mixBdieved (.eat (.cooked .fire))).ruling = .mutar ∧
    (evalResolution mixBdieved (.eat (.cooked .fire))).isKuliAlma = true ∧
    (evalFullPsakTree mixBdieved (.eat (.cooked .fire))).branchCount = 0 := by
  intro softEgg mixLchatchila mixBdieved
  have h_kuli : (evalResolution mixBdieved (.eat (.cooked .fire))).isKuliAlma = true := by
    cases s <;> cases mom <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h_kuli, ?_⟩
  · cases s <;> cases mom <;> decide
  · cases s <;> cases mom <;> decide
  · cases s <;> cases mom <;> decide
  · cases s <;> cases mom <;> decide
  · cases s <;> cases mom <;> decide
  · rw [evalResolution_kuliAlma_universal mixBdieved (.eat (.cooked .fire)) h_kuli shita NamedPosek.rema.shita87]
    cases s <;> cases mom <;> decide
  · cases s <;> cases mom <;> decide

/-- **SA YD 87:5 Detached Hard-Shelled Unlaid Egg (*Pareve L'Kuli Alma*):**
A detached unlaid egg with white + yolk + hard shell (`hasWhite = true, hasHardShell = true,
attachedToGidin = false`) is `MUTAR` *L'Kuli Alma* across EVERY `Shita87` and `RulingContext`. -/
theorem seif_87_5_hard_shell_detached_mutar_kuli_alma
    (shita : Shita87) (s : KosherLivestock) (mom heker : Bool) (ctx : RulingContext) (act : MixtureAction) :
    let hardEgg : UnlaidEggState := { hasWhite := true, hasHardShell := true, attachedToGidin := false }
    let mix : FoodMixture := ⟨.ofTahor (.eggUnlaid hardEgg) .kosher, .liveAnimalMilk (.behemahTehorah s) mom, heker, ctx⟩
    (evalFullPsakWithShita shita mix act).ruling = .mutar ∧
    (evalResolution mix act).isKuliAlma = true ∧
    (evalFullPsakTree mix act).branchCount = 0 := by
  intro hardEgg mix
  have h_kuli : (evalResolution mix act).isKuliAlma = true := by
    cases s <;> cases mom <;> cases heker <;> cases ctx <;> cases act with
    | cook cm => cases cm <;> decide
    | eat st => cases st with | cold => decide | cooked cm => cases cm <;> decide
    | benefit st => cases st with | cold => decide | cooked cm => cases cm <;> decide
  refine ⟨?_, h_kuli, ?_⟩
  · rw [evalResolution_kuliAlma_universal mix act h_kuli shita NamedPosek.rema.shita87]
    cases s <;> cases mom <;> cases heker <;> cases ctx <;> cases act with
    | cook cm => cases cm <;> decide
    | eat st => cases st with | cold => decide | cooked cm => cases cm <;> decide
    | benefit st => cases st with | cold => decide | cooked cm => cases cm <;> decide
  · cases s <;> cases mom <;> cases heker <;> cases ctx <;> cases act with
    | cook cm => cases cm <;> decide
    | eat st => cases st with | cold => decide | cooked cm => cases cm <;> decide
    | benefit st => cases st with | cold => decide | cooked cm => cases cm <;> decide

/-- **87:6 Male Animal Milk (*Chalav Zachar*) Machlokes Fix:**
Rema (*yesh omrim*) and Shach permit eating beef with male-animal milk, whereas Rambam,
Mechaber, and Tosafos forbid it *D'Rabbanan* (*patur aval assur*). -/
theorem seif_87_6_male_milk_machlokes (s1 s2 : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s1 .flesh .kosher, .maleAnimalMilk (.behemahTehorah s2), false, .bdieved⟩ (.eat (.cooked .fire)) =
      [.rema, .shach] := by
  cases s1 <;> cases s2 <;> decide

/-- **M2 Regression (SA YD 87:7 & 89):** A *shalil* fetus from a kosher wild animal
(*chayah*) is rabbinic meat and requires waiting before dairy, consistent with *chayah* flesh. -/
theorem seif_87_7_chayah_shalil_requires_wait :
    requiresWaitBeforeDairy (.chayahTehorah .shalilFetus .kosher) = true := rfl

/-- **87:9 Liquid vs. Curdled Stomach Milk Spectrum:** -/
theorem seif_87_9_stomach_milk_split (s : KosherLivestock) :
    poskimWhoPermit ⟨.behemahTehorah s .flesh .kosher, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire) =
      [.rambamRif, .mechaber] ∧
    poskimWhoPermit ⟨.behemahTehorah s .flesh .kosher, .stomachMilkKarush, false, .lchatchila⟩ (.eat (.cooked .fire)) =
      [.rambamRif, .mechaber, .tosafosRosh, .rema, .shach] := by
  cases s <;> decide

/-- **PR #5 Audit #8 Invariant (Zero-Volume Rennet Always Permitted):**
With zero rennet volume (`rennetVol = 0`), `evalSiman87CheeseRennetBdieved` ALWAYS
evaluates to `.mutar` across EVERY `CheeseRennet`, `milkVol`, `hasPermitted`, and `suff`. -/
theorem rennet_zero_vol_always_mutar
    (rennet : CheeseRennet) (milkVol : Nat)
    (hasPermitted : Bool) (suff : Epistemic) :
    (evalSiman87CheeseRennetBdieved rennet milkVol 0 hasPermitted suff).floorRuling = .mutar := by
  cases rennet <;>
    simp [evalSiman87CheeseRennetBdieved, Seif10.evalKarushRennet,
          Seif10.evalSaltedTzalulRennet, Seif10.evalSaltedTzalul,
          Seif11.evalKosherSkinRennet, Seif11.evalKosherSkin,
          Seif11.evalNeveilahSkinRennet, applyMaamidAndBitul, hasSixtyFold,
          ScopedVerdict.floorRuling]

/-- **87:10–11 Exact-Volume Rennet + *Posek* Boundary Theorems:** -/
theorem seif_87_11_neveilah_maamid_1000x_still_assur (r : Nat) (h_pos : 0 < r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah (1000 * r) r false).floorRuling =
      .assur .doraisa := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  unfold evalSiman87CheeseRennetBdieved Seif11.evalNeveilahSkinRennet
  simp only [h_ne, Bool.false_eq_true, ↓reduceIte]
  rw [sole_assur_maamid_never_nullified (1000 * r) r h_pos .doraisa]
  rfl

theorem seif_87_11_zeh_vezeh_gorem_60x_permits (m r : Nat) (h_60 : m ≥ 60 * r) :
    (evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .vadaiTrue).floorRuling =
      .mutar := by
  unfold evalSiman87CheeseRennetBdieved Seif11.evalNeveilahSkinRennet
  cases hr : (r == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [zeh_vezeh_gorem_restores_bitul true true m r h_60 .doraisa]
    rfl
  · simp only [↓reduceIte, ScopedVerdict.floorRuling]

theorem seif_87_11_uncertain_sufficiency_with_60x_triggers_posek_boundary
    (m r : Nat) (h_pos : 0 < r) (h_60 : m ≥ 60 * r) :
    (combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]).isFullyFormal =
      false := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = true := by unfold hasSixtyFold; simp [h_60]
  simp [evalSiman87CheeseRennetBdieved, Seif11.evalNeveilahSkinRennet,
        h_ne, h_sf, combineVerdicts, PsakResult.isFullyFormal]

theorem seif_87_11_uncertain_sufficiency_below_60x_is_formally_doraisa
    (m r : Nat) (h_pos : 0 < r) (h_lt : m < 60 * r) :
    let res := combineVerdicts [evalSiman87CheeseRennetBdieved .forbiddenStomachSkinNeveilah m r true .safek]
    res.ruling = .assur .doraisa ∧ res.isFullyFormal = true := by
  have h_ne : (r == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h_sf : hasSixtyFold m r = false := below_sixty_fold_fails_bitul m r h_pos h_lt
  simp [evalSiman87CheeseRennetBdieved, Seif11.evalNeveilahSkinRennet,
        h_ne, h_sf, combineVerdicts, PsakResult.isFullyFormal,
        ScopedVerdict.floorRuling, Ruling.combine]

/-- **Tier-Ceiling Invariant (SA YD 87:1):**
Cold eating or cold *hana'ah* NEVER triggers a *Basar B'Chalav D'Oraisa* ruling
under ANY mixture or *shita* combination. -/
theorem cold_mixture_never_basar_bechalav_doraisa
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (mix : FoodMixture) :
    evalBasarBeChalavRuling mix (.eat .cold) ≠ .assur .doraisa ∧
    evalBasarBeChalavRuling mix (.benefit .cold) ≠ .assur .doraisa := by
  have maris_not_dor :
      ∀ (r : Ruling) (hk he : Bool),
        applyMarisAyin .mutar (some r) hk he ≠ .assur .doraisa := by
    intro r hk he
    unfold applyMarisAyin
    cases r with
    | mutar => simp
    | assur t =>
      cases t <;> cases hk <;> cases he <;>
        cases ‹MarisAyinOnDerabananRule›.appliesOnDerabanan <;> simp
  constructor
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.eat .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | neveilah_fire_cook _ _ hact => cases hact
    | neveilah_fire_hanaah_assur _ _ hact _ => cases hact
    | maris_ayin_rule r he _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma
  · intro h
    have hp := (evalBasarBeChalav_iff_prohibits mix (.benefit .cold) .doraisa).mp h
    cases hp with
    | torah_fire_cooked _ _ hf => simp [isFireCookedAction] at hf
    | neveilah_fire_cook _ _ hact => cases hact
    | neveilah_fire_hanaah_assur _ _ hact _ => cases hact
    | maris_ayin_rule r he _ _ _ hma => exact maris_not_dor r mix.hasHeker he hma

/-- **Adversarial Safety Invariant (Human Flesh in Milk — Rema YD 79:1):**
Eating human flesh in ANY liquid ALWAYS evaluates to `ASSUR (D'Oraisa)` (Issur Aseh)
under `evalFullPsak`, across EVERY *shita* configuration! -/
theorem human_flesh_in_milk_eat_always_doraisa
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (liq : MilkSubstance) (heker : Bool)
    (ctx : RulingContext) (st : MixtureState) :
    let mix : FoodMixture := ⟨.human .flesh, liq, heker, ctx⟩
    (evalFullPsak mix (.eat st)).ruling = .assur .doraisa := by
  intro mix
  apply combineVerdicts_preserves_doraisa_floor _ (evalMeatBasicKashrus mix.meat (.eat st) true)
  · simp [evalBasicKashrus]
  · exact human_flesh_never_mutar_to_eat st true

/-- **PR #5 Audit #6 Invariant (Human Blood in Kosher Milk Mixture — Rema YD 66:10):**
Per Rema YD 66:10 (*אינו אוסר תערובתו*), human blood mixed into kosher cow milk does NOT
forbid the mixture (unlike standalone separated human blood, which is *Assur D'Rabbanan*
for *Mar'is Ayin* under SA YD 66:10). -/
theorem human_blood_in_kosher_milk_eat_mutar_rema_66_10
    [NeveilahInMilkHanaahRule]
    [MarisAyinOnDerabananRule] [MarisAyinOnTemeahRule] [MaleAnimalMilkRule]
    [RawWheyRule] [LiquidStomachMilkRule] [UnlaidEggMeorahBgidinRule] [UnlaidEggSoftShellRule]
    (s : KosherLivestock) (mom heker : Bool)
    (ctx : RulingContext) (st : MixtureState) :
    let mix : FoodMixture := ⟨.human .blood, .liveAnimalMilk (.behemahTehorah s .kosher) mom, heker, ctx⟩
    (evalFullPsak mix (.eat st)).ruling = .mutar := by
  intro mix
  cases s <;> cases mom <;> cases ctx <;> cases st with
  | cold =>
    simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
          MeatBasicOutcome.toScopedVerdict, Siman66.isBloodPortion, Siman66.evalBloodEating,
          Siman66.BloodEatingOutcome.toScopedVerdict, evalMilkBasicKashrus,
          Siman81.evalMilkBasicKashrus, Siman81.evalMilkBasicKashrusOutcome,
          Siman81.evalMilkEating, Siman81.MilkBasicOutcome.toScopedVerdict,
          evalBasarBeChalavVerdict, deriveSiman87_fst_eq, deriveIntrinsic, deriveMeatClass,
          deriveMilkClass, resembledTorahDish, combineVerdicts, Ruling.combine,
          ScopedVerdict.floorRuling, mix]
  | cooked cm =>
    cases cm <;>
      simp [evalFullPsak, evalBasicKashrus, evalMeatBasicKashrus, evalMeatBasicKashrusOutcome,
            MeatBasicOutcome.toScopedVerdict, Siman66.isBloodPortion, Siman66.evalBloodEating,
            Siman66.BloodEatingOutcome.toScopedVerdict, evalMilkBasicKashrus,
            Siman81.evalMilkBasicKashrus, Siman81.evalMilkBasicKashrusOutcome,
            Siman81.evalMilkEating, Siman81.MilkBasicOutcome.toScopedVerdict,
            evalBasarBeChalavVerdict, deriveSiman87_fst_eq, deriveIntrinsic, deriveMeatClass,
            deriveMilkClass, resembledTorahDish, combineVerdicts, Ruling.combine,
            ScopedVerdict.floorRuling, mix]

/-- **Siman 87 Dispute-Detection Verification (All 8 Axes):**
Verifies that `evalResolution` isolates every Siman 87 *machlokes* axis cleanly
(including cold beef + almond milk `MarisAyinOnDerabanan`, YD 87:3 *neveilah*/*treifah*-in-milk
*hana'ah*, and BOTH YD 87:5 unlaid-egg disputes) and returns *L'Kuli Alma* for standard
fire-cooked beef and cow milk. -/
theorem evalResolution_detects_siman87_machlokos :
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩ (.eat (.cooked .fire))).isKuliAlma = true ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .pareveSubstitute, false, .lchatchila⟩ (.eat .cold)).activeDisputes = [disputeMarisAyinOnDerabanan] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .neveilah, .liveAnimalMilk (.behemahTehorah .shor) false, false, .bdieved⟩ (.benefit (.cooked .fire))).activeDisputes = [disputeNeveilahInMilkHanaah] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .maleAnimalMilk (.behemahTehorah .shor), false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeMaleAnimalMilk] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .rawWheyNesiuvai, false, .bdieved⟩ (.eat (.cooked .fire))).activeDisputes = [disputeRawWhey] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .stomachMilkTzalul, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeLiquidStomachMilk] ∧
    (evalResolution ⟨.behemahTehorah .shor .flesh .kosher, .liveAnimalMilk .behemahTemeah false, false, .lchatchila⟩ (.cook .fire)).activeDisputes = [disputeMarisAyinOnTemeah] ∧
    (evalResolution ⟨.ofTahor (.eggUnlaid ⟨true, true, true⟩) .kosher, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩ (.eat (.cooked .fire))).activeDisputes = [disputeUnlaidEggMeorahBgidin] ∧
    (evalResolution ⟨.ofTahor (.eggUnlaid ⟨true, false, false⟩) .kosher, .liveAnimalMilk (.behemahTehorah .shor) false, false, .lchatchila⟩ (.eat (.cooked .fire))).activeDisputes = [disputeUnlaidEggSoftShell] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Constructive Se'if 10–11 Rennet Derivation (`RennetDeriv`) & Receipt -/

/-- Constructive `Type`-valued derivation for Se'if 10–11 cheese rennet evaluation,
carrying exact `Nat` 60× arithmetic witnesses! -/
inductive RennetDeriv
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool) (permittedAloneSufficient : Epistemic) :
    ScopedVerdict → Type where
  | karush_pirsha (h : rennet = .stomachMilkSaltedCurdledKarush) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav Seif10.anchorKarushRennet.toCitation)
  | tzalul_bitul_ok
      (h : rennet = .stomachMilkSaltedLiquidTzalul)
      (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav Seif10.anchorTzalulOk.toCitation)
  | tzalul_below_60
      (h : rennet = .stomachMilkSaltedLiquidTzalul)
      (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .basarBeChalav .derabanan Seif10.anchorTzalulAssur.toCitation)
  | kosher_skin_bitul_ok
      (h : rennet = .kosherStomachSkinOrHaKeivah)
      (h60 : rennetVol = 0 ∨ hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .basarBeChalav Seif11.anchorKosherOk.toCitation)
  | kosher_skin_below_60
      (h : rennet = .kosherStomachSkinOrHaKeivah)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .basarBeChalav .derabanan Seif11.anchorKosherAssur.toCitation)
  | neveilah_zero_vol
      (h : rennet = .forbiddenStomachSkinNeveilah) (h0 : rennetVol = 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .maachalosAsuros Seif11.anchorNeveilahZero.toCitation)
  | neveilah_sole_maamid
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_no_perm : hasPermittedCoagulantAlso = false) (hpos : rennetVol ≠ 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa Seif11.anchorNeveilahMaamid.toCitation)
  | neveilah_zvzg_sufficient_ok
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiTrue)
      (hpos : rennetVol ≠ 0)
      (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.notApplicable .maachalosAsuros Seif11.anchorZvzgOk.toCitation)
  | neveilah_zvzg_below_60
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiTrue ∨ permittedAloneSufficient = .safek)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = false) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa Seif11.anchorZvzgBelow60.toCitation)
  | neveilah_zvzg_insufficient
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .vadaiFalse)
      (hpos : rennetVol ≠ 0) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.applies .maachalosAsuros .doraisa Seif11.anchorZvzgInsufficient.toCitation)
  | neveilah_zvzg_safek_posek_boundary
      (h : rennet = .forbiddenStomachSkinNeveilah)
      (h_perm : hasPermittedCoagulantAlso = true)
      (h_suff : permittedAloneSufficient = .safek)
      (hpos : rennetVol ≠ 0) (h60 : hasSixtyFold milkVol rennetVol = true) :
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient
        (.needsPosek .maachalosAsuros (.assur .doraisa)
          "60x milk is present, but it is uncertain whether the permitted coagulant alone could set the cheese (Shach vs. Taz YD 87:11; Hefsed Merubah) — fail-safe D'Oraisa unless a Posek rules leniently."
          Seif11.anchorZvzgSafek.toCitation)

def RennetDeriv.findings
    {rennet : CheeseRennet} {milkVol rennetVol : Nat}
    {hasPerm : Bool} {suff : Epistemic} {v : ScopedVerdict} :
    RennetDeriv rennet milkVol rennetVol hasPerm suff v → List IssurFinding
  | .karush_pirsha _                               => []
  | .tzalul_bitul_ok _ _                           => []
  | .tzalul_below_60 _ _                           => [⟨.basarBeChalav, .derabanan, Seif10.anchorTzalulAssur⟩]
  | .kosher_skin_bitul_ok _ _                      => []
  | .kosher_skin_below_60 _ _ _                    => [⟨.basarBeChalav, .derabanan, Seif11.anchorKosherAssur⟩]
  | .neveilah_zero_vol _ _                         => []
  | .neveilah_sole_maamid _ _ _                    => [⟨.maachalosAsuros, .doraisa .lav, Seif11.anchorNeveilahMaamid⟩]
  | .neveilah_zvzg_sufficient_ok _ _ _ _ _         => []
  | .neveilah_zvzg_below_60 _ _ _ _ _              => [⟨.maachalosAsuros, .doraisa .lav, Seif11.anchorZvzgBelow60⟩]
  | .neveilah_zvzg_insufficient _ _ _ _            => [⟨.maachalosAsuros, .doraisa .lav, Seif11.anchorZvzgInsufficient⟩]
  | .neveilah_zvzg_safek_posek_boundary _ _ _ _ _  => [⟨.maachalosAsuros, .doraisa .lav, Seif11.anchorZvzgSafek⟩]

def RennetDeriv.toDerivationNode
    {rennet : CheeseRennet} {milkVol rennetVol : Nat}
    {hasPerm : Bool} {suff : Epistemic} {v : ScopedVerdict} :
    RennetDeriv rennet milkVol rennetVol hasPerm suff v → DerivationNode
  | .karush_pirsha _ =>
    .node "YD87.rennet.karush_pirsha"
      "Curdled stomach milk (karush) is mere pirsha -> Not Applicable (no 60x needed)"
      Seif10.anchorKarushRennet [("rennet", rennet.pretty)] [] []
  | .tzalul_bitul_ok _ _ =>
    .node "YD87.rennet.tzalul_bitul_ok"
      "Salted liquid stomach milk nullified in 60x -> Not Applicable"
      Seif10.anchorTzalulOk
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}")] [] []
  | .tzalul_below_60 _ _ =>
    .node "YD87.rennet.tzalul_below_60"
      "Salted liquid stomach milk lacks 60x -> ASSUR (D'Rabbanan)"
      Seif10.anchorTzalulAssur
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .kosher_skin_bitul_ok _ _ =>
    .node "YD87.rennet.kosher_skin_bitul_ok"
      "Kosher stomach skin is nullified in 60x -> Not Applicable"
      Seif11.anchorKosherOk
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}")] [] []
  | .kosher_skin_below_60 _ _ _ =>
    .node "YD87.rennet.kosher_skin_below_60"
      "Kosher stomach skin lacks 60x -> ASSUR (D'Rabbanan)"
      Seif11.anchorKosherAssur
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .neveilah_zero_vol _ _ =>
    .node "YD87.rennet.neveilah_zero_vol"
      "Zero forbidden rennet volume -> Not Applicable"
      Seif11.anchorNeveilahZero [("rennetVol", "0")] [] []
  | .neveilah_sole_maamid _ _ _ =>
    .node "YD87.rennet.neveilah_sole_maamid"
      "Forbidden neveilah skin is sole active Ma'amid (lo batel even in 1000x) -> ASSUR (D'Oraisa — Lav)"
      Seif11.anchorNeveilahMaamid
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("hasPermittedCoagulantAlso", "false")] [] []
  | .neveilah_zvzg_sufficient_ok _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_sufficient_ok"
      "Zeh V'Zeh Gorem with independently sufficient permitted coagulant + 60x bitul -> Not Applicable (b'dieved)"
      Seif11.anchorZvzgOk
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}"),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []
  | .neveilah_zvzg_below_60 _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_below_60"
      "Below 60x against forbidden rennet despite Zeh V'Zeh Gorem -> ASSUR (D'Oraisa — Lav)"
      Seif11.anchorZvzgBelow60
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} < {60 * rennetVol}")] [] []
  | .neveilah_zvzg_insufficient _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_insufficient"
      "Permitted coagulant could not set cheese alone -> neveilah remains active Ma'amid (lo batel) -> ASSUR (D'Oraisa — Lav)"
      Seif11.anchorZvzgInsufficient
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []
  | .neveilah_zvzg_safek_posek_boundary _ _ _ _ _ =>
    .node "YD87.rennet.neveilah_zvzg_safek_posek_boundary"
      "60x milk present, but permitted coagulant sufficiency is Safek -> POSEK BOUNDARY (Fail-safe D'Oraisa — Lav)"
      Seif11.anchorZvzgSafek
      [("milkVol", toString milkVol), ("rennetVol", toString rennetVol),
       ("threshold_60x", s!"60 * {rennetVol} = {60 * rennetVol}"),
       ("witness", s!"{milkVol} >= {60 * rennetVol}"),
       ("permittedAloneSufficient", prettyEpistemic suff)] [] []

/-- Exhaustive constructive deriver for Se'if 10–11 cheese rennet (*b'dieved*).
Always dispatches `rennetVol = 0` on `forbiddenStomachSkinNeveilah` to `neveilah_zero_vol`. -/
def deriveSiman87CheeseRennetBdieved
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) :
    Σ v : ScopedVerdict,
      RennetDeriv rennet milkVol rennetVol hasPermittedCoagulantAlso permittedAloneSufficient v :=
  match rennet with
  | .stomachMilkSaltedCurdledKarush => ⟨_, .karush_pirsha rfl⟩
  | .stomachMilkSaltedLiquidTzalul =>
    match h60 : hasSixtyFold milkVol rennetVol with
    | true  => ⟨_, .tzalul_bitul_ok rfl h60⟩
    | false => ⟨_, .tzalul_below_60 rfl h60⟩
  | .kosherStomachSkinOrHaKeivah =>
    match h0 : rennetVol with
    | 0 => ⟨_, .kosher_skin_bitul_ok rfl (Or.inl rfl)⟩
    | n + 1 =>
      match h60 : hasSixtyFold milkVol (n + 1) with
      | true  => ⟨_, .kosher_skin_bitul_ok rfl (Or.inr h60)⟩
      | false => ⟨_, .kosher_skin_below_60 rfl (by omega) h60⟩
  | .forbiddenStomachSkinNeveilah =>
    match h0 : rennetVol with
    | 0 => ⟨_, .neveilah_zero_vol rfl rfl⟩
    | n + 1 =>
      match hperm : hasPermittedCoagulantAlso with
      | false => ⟨_, .neveilah_sole_maamid rfl rfl (by omega)⟩
      | true =>
        match hsuff : permittedAloneSufficient with
        | .vadaiTrue =>
          match h60 : hasSixtyFold milkVol (n + 1) with
          | true  => ⟨_, .neveilah_zvzg_sufficient_ok rfl rfl rfl (by omega) h60⟩
          | false => ⟨_, .neveilah_zvzg_below_60 rfl rfl (Or.inl rfl) (by omega) h60⟩
        | .vadaiFalse =>
          ⟨_, .neveilah_zvzg_insufficient rfl rfl rfl (by omega)⟩
        | .safek =>
          match h60 : hasSixtyFold milkVol (n + 1) with
          | false => ⟨_, .neveilah_zvzg_below_60 rfl rfl (Or.inr rfl) (by omega) h60⟩
          | true  => ⟨_, .neveilah_zvzg_safek_posek_boundary rfl rfl rfl (by omega) h60⟩

/-- Helper distinguishing open `PosekBoundary` verdicts from fully formal ones. -/
private def isNeedsPosekVerdict : ScopedVerdict → Bool
  | .needsPosek _ _ _ _ => true
  | .notApplicable _ _  => false
  | .applies _ _ _      => false

/-- **Strong Rennet Soundness Theorem (Floor Ruling AND `PosekBoundary` Equivalence):**
`deriveSiman87CheeseRennetBdieved` agrees with `evalSiman87CheeseRennetBdieved` on BOTH
`floorRuling` AND `isNeedsPosekVerdict` (cannot silently drop a `PosekBoundary`!) for ALL inputs. -/
theorem deriveSiman87CheeseRennet_eq_eval
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic) :
    let vd := (deriveSiman87CheeseRennetBdieved rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient).1
    let ve := evalSiman87CheeseRennetBdieved rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient
    vd.floorRuling = ve.floorRuling ∧ isNeedsPosekVerdict vd = isNeedsPosekVerdict ve := by
  dsimp only
  cases rennet with
  | stomachMilkSaltedCurdledKarush => exact ⟨rfl, rfl⟩
  | stomachMilkSaltedLiquidTzalul =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved
           Seif10.evalSaltedTzalulRennet Seif10.evalSaltedTzalul
    split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
  | kosherStomachSkinOrHaKeivah =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved
           Seif11.evalKosherSkinRennet Seif11.evalKosherSkin applyMaamidAndBitul
    cases rennetVol with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
  | forbiddenStomachSkinNeveilah =>
    unfold deriveSiman87CheeseRennetBdieved evalSiman87CheeseRennetBdieved
           Seif11.evalNeveilahSkinRennet applyMaamidAndBitul
    cases rennetVol with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hne : (n + 1 == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hasPermittedCoagulantAlso with
      | false =>
        simp [ScopedVerdict.floorRuling, isNeedsPosekVerdict]
      | true =>
        cases permittedAloneSufficient with
        | vadaiTrue =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]
        | vadaiFalse =>
          exact ⟨rfl, rfl⟩
        | safek =>
          dsimp only
          split <;> rename_i h60 <;> simp [h60, ScopedVerdict.floorRuling, isNeedsPosekVerdict]

/-- **Pure Spec-to-Verdict Rennet Equivalence Theorem:**
The citation-bearing `evalSiman87CheeseRennetBdieved` agrees identically with the
pure string-free `Spec` evaluator `evalSiman87CheeseRennetOutcome` across ALL inputs. -/
theorem evalSiman87CheeseRennetBdieved_matches_outcome
    (rennet : CheeseRennet) (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic) :
    let v := evalSiman87CheeseRennetBdieved rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient
    match evalSiman87CheeseRennetOutcome rennet milkVol rennetVol
        hasPermittedCoagulantAlso permittedAloneSufficient with
    | .permitted    => v.floorRuling = .mutar ∧ isNeedsPosekVerdict v = false
    | .forbidden t  => v.floorRuling = .assur t ∧ isNeedsPosekVerdict v = false
    | .needsPosek t => v.floorRuling = .assur t ∧ isNeedsPosekVerdict v = true := by
  dsimp only
  cases rennet with
  | stomachMilkSaltedCurdledKarush => exact ⟨rfl, rfl⟩
  | stomachMilkSaltedLiquidTzalul =>
    unfold evalSiman87CheeseRennetBdieved evalSiman87CheeseRennetOutcome
           Seif10.evalSaltedTzalulRennet Seif10.evalSaltedTzalul
    cases hasSixtyFold milkVol rennetVol <;> exact ⟨rfl, rfl⟩
  | kosherStomachSkinOrHaKeivah =>
    unfold evalSiman87CheeseRennetBdieved evalSiman87CheeseRennetOutcome
           Seif11.evalKosherSkinRennet Seif11.evalKosherSkin
    cases applyMaamidAndBitul false true hasPermittedCoagulantAlso milkVol rennetVol .derabanan <;>
      exact ⟨rfl, rfl⟩
  | forbiddenStomachSkinNeveilah =>
    unfold evalSiman87CheeseRennetBdieved evalSiman87CheeseRennetOutcome
           Seif11.evalNeveilahSkinRennet Seif11.evalNeveilahSkin
    cases rennetVol == 0 with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hasPermittedCoagulantAlso with
      | false =>
        cases applyMaamidAndBitul true true false milkVol rennetVol .doraisa <;> exact ⟨rfl, rfl⟩
      | true =>
        simp only [↓reduceIte]
        cases permittedAloneSufficient with
        | vadaiTrue =>
          cases applyMaamidAndBitul true true true milkVol rennetVol .doraisa <;> exact ⟨rfl, rfl⟩
        | vadaiFalse => exact ⟨rfl, rfl⟩
        | safek =>
          cases hasSixtyFold milkVol rennetVol <;> exact ⟨rfl, rfl⟩

/-- **4-Part `PsakReceipt` Entrypoint for Siman 87:10–11 Cheese Rennet (*B'Dieved*).**
Emits context-relevant `scenarioFacts` (never showing `permittedAloneSufficient` when
no permitted coagulant is present, nor a misleading 60× threshold for `karush` or sole `ma'amid`). -/
def evalSiman87RennetReceipt
    (title : String) (rennet : CheeseRennet)
    (milkVol rennetVol : Nat)
    (hasPermittedCoagulantAlso : Bool)
    (permittedAloneSufficient : Epistemic := .vadaiTrue) : PsakReceipt :=
  let d := deriveSiman87CheeseRennetBdieved rennet milkVol rennetVol
    hasPermittedCoagulantAlso permittedAloneSufficient
  let step : CertifiedStep :=
    { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }
  let cp := combineCertifiedSteps [step]
  let bitulRelevant : Bool :=
    match rennet with
    | .stomachMilkSaltedCurdledKarush => false
    | .stomachMilkSaltedLiquidTzalul  => true
    | .kosherStomachSkinOrHaKeivah    => true
    | .forbiddenStomachSkinNeveilah   => hasPermittedCoagulantAlso
  let rennetVolStr :=
    if bitulRelevant then s!"{rennetVol} units (60x threshold = {60 * rennetVol})"
    else s!"{rennetVol} units"
  let zvzgFacts : List (String × String) :=
    match rennet with
    | .forbiddenStomachSkinNeveilah =>
      [ ("Permitted Coagulant Also Present", if hasPermittedCoagulantAlso then "Yes" else "No") ] ++
      (if hasPermittedCoagulantAlso then
         [ ("Permitted Coagulant Alone Sufficient", prettyEpistemic permittedAloneSufficient) ]
       else [])
    | .stomachMilkSaltedCurdledKarush
    | .stomachMilkSaltedLiquidTzalul
    | .kosherStomachSkinOrHaKeivah => []
  { schemaVersion := 1
    title := title
    scenarioFacts :=
      [ ("Rennet Source", rennet.pretty)
      , ("Milk Volume", s!"{milkVol} units")
      , ("Rennet Volume", rennetVolStr) ] ++
      zvzgFacts ++
      [ ("Context", "B'Dieved (after the fact)") ]
    checkedDomains := siman87RennetCheckedDomains
    uncheckedDomains := siman87RennetUncheckedDomains
    assumedMetzius := siman87RennetAssumedMetzius
    taintReasons := []
    positions :=
      [{ assumptions := []
         status := deriveStatusTier cp.result cp.activeFindings
         result := cp.result
         activeFindings := cp.activeFindings
         derivations := cp.derivations }] }

end HalachaLib.YorehDeah.Siman87
