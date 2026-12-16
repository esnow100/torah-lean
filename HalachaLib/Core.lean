/-!
# `HalachaLib.Core` — Compositional Foundations for Halachic Normativity, Receipts & Sfeikos

Upgraded Step-1 core architecture shared across all Simanim:
1. **Normative Lattice (`NormTier`, `Ruling`, `Ruling.combine`)**:
   Prohibitions combine monotonically via their supremum (`doraisa > derabanan > mutar`),
   with proved algebraic laws (`combine_comm`, `combine_assoc`, `combine_never_weakens`).
2. **Multi-Issur Composition & Open-Texture Boundaries (`ScopedVerdict`, `PsakResult`)**:
   - Individual halachic modules (e.g., *Basar B'Chalav*) return a `ScopedVerdict`
     (`notApplicable`, `applies`, or `needsPosek`), NEVER claiming global permissibility on their own.
   - `combineVerdicts` aggregates all active *issur* modules into a `PsakResult` with
     full citation receipts and explicit *She'eilas Chacham* (`needsPosek`) boundaries
     (inspired by LegalLean's `FormalisationBoundary`).
   - Proved safety theorem (`combineVerdicts_preserves_doraisa`): if ANY module flags a
     *D'Oraisa* prohibition, the combined psak can NEVER resolve to `.mutar`.
3. **Generic, Coherent *Sfek Sfeika* (`SfekSfeikaWitness` & 2×2 Outcome-Space *Rov* Model)**:
   - Parameterized over any `Ground` type (no hardcoded Shabbos/Shechita enums in `Core`).
   - Enforces *Ein Efshar L'varer*, *Ein Shem Echad*, and *Ein Satrei Ahadei* (coherence).
   - Includes a mathematical 2×2 world-space model deriving *why* two independent doubts
     yield a 3-of-4 majority (*Rov*) while *Shem Echad* collapses to 2-of-4 (50/50).
4. **Parameterized Cross-Torah Meta-Principles**:
   - `SafekDoraisaRule`, `SafekDerabananRule`
   - `MarisAyinOnDerabananRule` + `applyMarisAyin` (with explicit `hekerEffective` flag)
   - Exact `Nat` volume arithmetic for *Bitul b'Shishim* (`hasSixtyFold`) + `applyMaamidAndBitul`
     (*Davar HaMa'amid Lo Batel* + *Zeh V'Zeh Gorem*).
-/

namespace HalachaLib

/-! ## 1. Normative Tiers & Ruling Lattice -/

/-- Normative authority tier of a prohibition. -/
inductive NormTier where
  | doraisa
  | derabanan
  deriving DecidableEq, Repr

/-- Practical halachic ruling (*psak*). -/
inductive Ruling where
  | mutar
  | assur (tier : NormTier)
  deriving DecidableEq, Repr

/-- Numeric severity rank for ordering (`mutar < derabanan < doraisa`). -/
def Ruling.severity : Ruling → Nat
  | .mutar => 0
  | .assur .derabanan => 1
  | .assur .doraisa => 2

/-- Whether a `Ruling` permits the action *l'ma'aseh*. -/
def Ruling.isPermitted : Ruling → Bool
  | .mutar => true
  | .assur _ => false

/-- Formatting helper for CLI reports and tables. -/
def Ruling.pretty : Ruling → String
  | .mutar => "MUTAR"
  | .assur .doraisa => "ASSUR (D'Oraisa)"
  | .assur .derabanan => "ASSUR (D'Rabbanan)"

/-- Supremum (strictest ruling) when two independent halachic prohibitions apply
to the same scenario. -/
def Ruling.combine (r1 r2 : Ruling) : Ruling :=
  match r1, r2 with
  | .assur .doraisa, _ => .assur .doraisa
  | _, .assur .doraisa => .assur .doraisa
  | .assur .derabanan, _ => .assur .derabanan
  | _, .assur .derabanan => .assur .derabanan
  | .mutar, .mutar => .mutar

theorem Ruling.combine_comm (r1 r2 : Ruling) :
    r1.combine r2 = r2.combine r1 := by
  cases r1 with
  | mutar =>
    cases r2 with
    | mutar => rfl
    | assur t2 => cases t2 <;> rfl
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar => rfl
    | assur t2 => cases t2 <;> rfl

theorem Ruling.combine_assoc (r1 r2 r3 : Ruling) :
    (r1.combine r2).combine r3 = r1.combine (r2.combine r3) := by
  cases r1 with
  | mutar =>
    cases r2 with
    | mutar =>
      cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
    | assur t2 =>
      cases t2 <;> cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar =>
      cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl
    | assur t2 =>
      cases t2 <;> cases r3 with
      | mutar => rfl
      | assur t3 => cases t3 <;> rfl

theorem Ruling.combine_mutar_left (r : Ruling) :
    Ruling.mutar.combine r = r := by
  cases r with
  | mutar => rfl
  | assur t => cases t <;> rfl

theorem Ruling.combine_mutar_right (r : Ruling) :
    r.combine .mutar = r := by
  rw [Ruling.combine_comm, Ruling.combine_mutar_left]

theorem Ruling.combine_doraisa_left (r : Ruling) :
    (Ruling.assur .doraisa).combine r = .assur .doraisa :=
  rfl

theorem Ruling.combine_doraisa_right (r : Ruling) :
    r.combine (.assur .doraisa) = .assur .doraisa := by
  rw [Ruling.combine_comm]
  rfl

/-- Combining another prohibition can NEVER weaken an existing ruling's severity. -/
theorem Ruling.combine_never_weakens_left (r1 r2 : Ruling) :
    r1.severity ≤ (r1.combine r2).severity := by
  cases r1 with
  | mutar => simp [Ruling.severity]
  | assur t1 =>
    cases t1 <;> cases r2 with
    | mutar => simp [Ruling.combine, Ruling.severity]
    | assur t2 => cases t2 <;> simp [Ruling.combine, Ruling.severity]

theorem Ruling.combine_never_weakens_right (r1 r2 : Ruling) :
    r2.severity ≤ (r1.combine r2).severity := by
  rw [Ruling.combine_comm]
  exact Ruling.combine_never_weakens_left r2 r1

/-! ## 2. Scoped Multi-Issur Verdicts, Receipts & *She'eilas Chacham* Boundaries -/

/-- Identifies which halachic prohibition (*shem issur*) produced a ruling.
Includes `.custom` so future Simanim never need to edit `Core.lean`. -/
inductive IssurId where
  | maachalosAsuros   -- Non-kosher animal species / neveilah / treifah (YD 79–81)
  | dam               -- Blood (YD 66)
  | basarBeChalav     -- Meat and milk (YD 87–97)
  | marisAyin         -- Appearance of transgression (cross-Torah)
  | custom (name : String)
  deriving DecidableEq, Repr

/-- Human-auditable source citation attached to every verdict ("psak receipt"). -/
structure Citation where
  source : String       -- e.g. "SA YD 87:3"
  principle : String    -- concise halachic rationale
  deriving DecidableEq, Repr

/-- Output of a **single** halachic topic/module (e.g., *Basar B'Chalav* alone).
Crucially, a module returns `.notApplicable` rather than `.mutar`, preventing
single-topic exemptions (like pork in milk in YD 87:3) from masquerading as
globally permitted food. -/
inductive ScopedVerdict where
  | notApplicable (issur : IssurId) (citation : Citation)
  | applies (issur : IssurId) (tier : NormTier) (citation : Citation)
  | needsPosek
      (issur : IssurId)
      (formalFloor : Ruling)
      (openQuestion : String)
      (citation : Citation)
  deriving DecidableEq, Repr

/-- The machine-verified floor ruling contributed by a single `ScopedVerdict`. -/
def ScopedVerdict.floorRuling : ScopedVerdict → Ruling
  | .notApplicable _ _ => .mutar
  | .applies _ tier _ => .assur tier
  | .needsPosek _ floor _ _ => floor

/-- Extract the citation attached to any `ScopedVerdict`. -/
def ScopedVerdict.citation : ScopedVerdict → Citation
  | .notApplicable _ c => c
  | .applies _ _ c => c
  | .needsPosek _ _ _ c => c

/-- Open-textured question requiring a human *Posek* (*Asei Lecha Rav*). -/
structure PosekBoundary where
  issur : IssurId
  question : String
  citation : Citation
  deriving DecidableEq, Repr

/-- Combined final *psak* across all evaluated halachic modules:
- `ruling`: strictest machine-verified ruling across all active *issurim*.
- `activeIssurim`: which specific prohibitions fired (`IssurId × NormTier`).
- `posekBoundaries`: non-empty whenever human *Posek* judgment is required
  (e.g., *hefsed merubah*, *sha'as hadchak*, contested *metzius*).
- `receipts`: full ordered audit trail of citations from every consulted module. -/
structure PsakResult where
  ruling : Ruling
  activeIssurim : List (IssurId × NormTier)
  posekBoundaries : List PosekBoundary
  receipts : List Citation
  deriving DecidableEq, Repr

/-- Whether the ruling is completely resolved by formal rules with no open
human-judgment boundaries. -/
def PsakResult.isFullyFormal (res : PsakResult) : Bool :=
  res.posekBoundaries.isEmpty

/-- Single fold step for `combineVerdicts`.
Note: `.needsPosek` verdicts with an `.assur tier` formal floor ALSO record
`(issur, tier)` in `activeIssurim`, ensuring `ruling` and `activeIssurim`
can never drift out of sync. -/
@[simp] def combineStep (acc : PsakResult) (v : ScopedVerdict) : PsakResult :=
  let nextRuling := acc.ruling.combine v.floorRuling
  let nextActive :=
    match v with
    | .applies issur tier _ => acc.activeIssurim ++ [(issur, tier)]
    | .needsPosek issur (.assur tier) _ _ => acc.activeIssurim ++ [(issur, tier)]
    | _ => acc.activeIssurim
  let nextBoundaries :=
    match v with
    | .needsPosek issur _ q c => acc.posekBoundaries ++ [⟨issur, q, c⟩]
    | _ => acc.posekBoundaries
  { ruling := nextRuling
    activeIssurim := nextActive
    posekBoundaries := nextBoundaries
    receipts := acc.receipts ++ [v.citation] }

/-- Combine a list of independent `ScopedVerdict`s from multiple halachic
modules into one unified `PsakResult`. -/
def combineVerdicts (verdicts : List ScopedVerdict) : PsakResult :=
  verdicts.foldl combineStep
    { ruling := .mutar
      activeIssurim := []
      posekBoundaries := []
      receipts := [] }

/-- Helper lemma: folding `Ruling.combine` starting from `.assur .doraisa`
always remains `.assur .doraisa`. -/
private theorem foldl_ruling_doraisa_invariant
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (h : acc.ruling = .assur .doraisa) :
    (vs.foldl combineStep acc).ruling = .assur .doraisa := by
  induction vs generalizing acc with
  | nil => exact h
  | cons v rest ih =>
    apply ih
    simp [combineStep, h, Ruling.combine_doraisa_left]

private theorem foldl_ruling_preserves_doraisa_member
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (v0 : ScopedVerdict)
    (h_mem : v0 ∈ vs)
    (h_dor : v0.floorRuling = .assur .doraisa) :
    (vs.foldl combineStep acc).ruling = .assur .doraisa := by
  induction vs generalizing acc with
  | nil => cases h_mem
  | cons v rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp h_mem with
    | inl h_eq =>
      subst h_eq
      apply foldl_ruling_doraisa_invariant
      simp [combineStep, h_dor, Ruling.combine_doraisa_right]
    | inr h_rest =>
      exact ih _ h_rest

/-- **Generalized Universal Safety Theorem (No Silent Permissiveness):**
If ANY consulted halachic module has a *D'Oraisa* floor ruling (whether
`.applies` OR `.needsPosek` with `.assur .doraisa` floor), then
`combineVerdicts` is mathematically guaranteed to rule `.assur .doraisa`. -/
theorem combineVerdicts_preserves_doraisa_floor
    (vs : List ScopedVerdict)
    (v0 : ScopedVerdict)
    (h_mem : v0 ∈ vs)
    (h_dor : v0.floorRuling = .assur .doraisa) :
    (combineVerdicts vs).ruling = .assur .doraisa :=
  foldl_ruling_preserves_doraisa_member _ vs v0 h_mem h_dor

/-- **Universal Safety Theorem (No Silent Permissiveness):**
If ANY consulted halachic module finds a *D'Oraisa* prohibition, then
`combineVerdicts` is mathematically guaranteed to rule `.assur .doraisa`
— no matter how many other modules return `.notApplicable`! -/
theorem combineVerdicts_preserves_doraisa
    (vs : List ScopedVerdict)
    (issur : IssurId)
    (c : Citation)
    (h_mem : ScopedVerdict.applies issur .doraisa c ∈ vs) :
    (combineVerdicts vs).ruling = .assur .doraisa :=
  combineVerdicts_preserves_doraisa_floor vs _ h_mem rfl

private theorem foldl_activeIssurim_consistent
    (acc : PsakResult)
    (vs : List ScopedVerdict)
    (h_acc : ∀ t, acc.ruling = .assur t → ∃ iss, (iss, t) ∈ acc.activeIssurim) :
    ∀ t, (vs.foldl combineStep acc).ruling = .assur t →
      ∃ iss, (iss, t) ∈ (vs.foldl combineStep acc).activeIssurim := by
  induction vs generalizing acc with
  | nil => exact h_acc
  | cons v rest ih =>
    apply ih
    intro t ht
    simp only [combineStep] at ht ⊢
    cases h_ar : acc.ruling with
    | mutar =>
      rw [h_ar, Ruling.combine_mutar_left] at ht
      cases v with
      | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at ht
      | applies iss tier _ =>
        simp [ScopedVerdict.floorRuling] at ht
        subst ht
        exact ⟨iss, List.mem_append_right _ (by simp)⟩
      | needsPosek iss floor _ _ =>
        simp [ScopedVerdict.floorRuling] at ht
        subst ht
        exact ⟨iss, List.mem_append_right _ (by simp)⟩
    | assur t_acc =>
      cases h_vf : v.floorRuling with
      | mutar =>
        rw [h_ar, h_vf, Ruling.combine_mutar_right] at ht
        cases ht
        rcases h_acc t h_ar with ⟨iss, hiss⟩
        cases v with
        | notApplicable _ _ => exact ⟨iss, hiss⟩
        | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
        | needsPosek _ floor _ _ =>
          cases floor with
          | mutar => exact ⟨iss, hiss⟩
          | assur _ => exact ⟨iss, List.mem_append_left _ hiss⟩
      | assur t_v =>
        cases t_acc <;> cases t_v <;> rw [h_ar, h_vf] at ht
        · -- doraisa, doraisa -> doraisa
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .doraisa h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩
        · -- doraisa, derabanan -> doraisa
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .doraisa h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩
        · -- derabanan, doraisa -> doraisa (comes from v)
          simp [Ruling.combine] at ht; subst ht
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies iss tier _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_right _ (by simp)⟩
          | needsPosek iss floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_right _ (by simp)⟩
        · -- derabanan, derabanan -> derabanan
          simp [Ruling.combine] at ht; subst ht
          rcases h_acc .derabanan h_ar with ⟨iss, hiss⟩
          cases v with
          | notApplicable _ _ => simp [ScopedVerdict.floorRuling] at h_vf
          | applies _ _ _ => exact ⟨iss, List.mem_append_left _ hiss⟩
          | needsPosek _ floor _ _ =>
            simp [ScopedVerdict.floorRuling] at h_vf; subst h_vf
            exact ⟨iss, List.mem_append_left _ hiss⟩

/-- **Structural Consistency Invariant:** Whenever `combineVerdicts` returns an
`.assur t` ruling, `activeIssurim` is guaranteed to contain at least one
`IssurId` at tier `t` (no orphaned prohibition rulings without an active *issur*). -/
theorem combineVerdicts_assur_has_activeIssur
    (vs : List ScopedVerdict) (t : NormTier)
    (h_assur : (combineVerdicts vs).ruling = .assur t) :
    ∃ iss, (iss, t) ∈ (combineVerdicts vs).activeIssurim :=
  foldl_activeIssurim_consistent _ vs (fun _ h => by cases h) t h_assur

/-! ### Dispute-Driven Resolution (*L'Kuli Alma* vs. Active *Machlokes* Axes)

Instead of polling every *Posek* in history (`O(N poskim)`), queries return a
uniform `HalachicResolution` whose `positions` list has:
- **1 unconditional entry (`conditions = []`, `activeDisputes = []`)** whenever
  no dispute affects the scenario (*L'Kuli Alma* — zero *Posek*-list bloat!), or
- **1 entry per active-dispute side** anchored only by the canonical *Poskim*
  for the specific dispute(s) that actually alter the outcome. -/

/-- Metadata & canonical anchor *Poskim* for a single atomic *machlokes* axis.
Extensible by string ID/metadata so new Simanim never edit `Core.lean`. -/
structure DisputeMeta where
  id : String                 -- e.g. "YD87:6.maleAnimalMilk"
  title : String              -- e.g. "Male Animal Milk (Chalav Zachar)"
  source : String             -- e.g. "SA & Rema YD 87:6"
  trueLabel : String          -- meaning when axis = true
  trueAnchors : List String   -- canonical Poskim holding true
  falseLabel : String         -- meaning when axis = false
  falseAnchors : List String  -- canonical Poskim holding false
  deriving DecidableEq, Repr

/-- One chosen side (`true` or `false`) of an active *machlokes*. -/
structure DisputeSide where
  dispute : DisputeMeta
  setting : Bool
  deriving DecidableEq, Repr

def DisputeSide.label (s : DisputeSide) : String :=
  if s.setting then s.dispute.trueLabel else s.dispute.falseLabel

def DisputeSide.anchors (s : DisputeSide) : List String :=
  if s.setting then s.dispute.trueAnchors else s.dispute.falseAnchors

/-- One distinct halachic position in a scenario's resolution:
- `assumptions = []` means this ruling holds **unconditionally (*L'Kuli Alma*)**.
- `assumptions ≠ []` lists the exact *shita* premise(s) under which `result` holds. -/
structure HalachicPosition where
  assumptions : List DisputeSide
  result : PsakResult
  deriving DecidableEq, Repr

/-- Uniform, single-source-of-truth halachic resolution:
Stores ONLY `positions : List HalachicPosition` (no redundant header field that
could drift out of sync!).
- *L'Kuli Alma* = a 1-element list whose `assumptions = []`.
- *Machlokes* = one entry per active-dispute side with its canonical anchors & receipts. -/
structure HalachicResolution where
  positions : List HalachicPosition
  deriving DecidableEq, Repr

/-- Derived table-header summary: all distinct active *machlokes* axes referenced
across `res.positions` (empty iff *L'Kuli Alma*). -/
def HalachicResolution.activeDisputes (res : HalachicResolution) : List DisputeMeta :=
  (res.positions.flatMap (fun p => p.assumptions.map (fun s => s.dispute))).eraseDups

/-- True iff there is a single unconditional ruling (`assumptions = []`). -/
def HalachicResolution.isKuliAlma (res : HalachicResolution) : Bool :=
  match res.positions with
  | [p] => p.assumptions.isEmpty
  | _   => false

/-- A named halachic tradition / *Posek* profile mapping dispute IDs to their held
positions across multiple Simanim (used to distinguish historically held positions
from synthetic cross-axis combinations like Mechaber on 92:4 + Rema on 95:2). -/
structure HalachicProfile where
  name : String
  valuation : String → Bool

/-- Whether a `HalachicPosition`'s assumptions are all satisfied by a given `HalachicProfile`. -/
def HalachicPosition.matchesProfile (prof : HalachicProfile) (pos : HalachicPosition) : Bool :=
  pos.assumptions.all (fun side => prof.valuation side.dispute.id == side.setting)

/-- Return the names of all profiles in `profiles` that hold every assumption of `pos`. -/
def HalachicPosition.matchingProfiles (profiles : List HalachicProfile) (pos : HalachicPosition) : List String :=
  (profiles.filter (fun p => pos.matchesProfile p)).map (·.name)

/-- Filter a `HalachicResolution` to positions held by at least one canonical profile
(unconditional *L'Kuli Alma* positions are always retained). -/
def HalachicResolution.canonicalPositions
    (profiles : List HalachicProfile) (res : HalachicResolution) : List HalachicPosition :=
  res.positions.filter (fun pos =>
    pos.assumptions.isEmpty || profiles.any (fun p => pos.matchesProfile p))

/-- Observable halachic outcome key for dispute sensitivity analysis:
captures BOTH the formal `ruling` AND any open `posekBoundaries`, so a
dispute that splits formal `ASSUR` vs. `needsPosek` is never misclassified
as *L'Kuli Alma*. -/
def PsakResult.outcomeKey (res : PsakResult) : Ruling × List PosekBoundary :=
  (res.ruling, res.posekBoundaries)

/-- Helper: `combineStep`'s `outcomeKey` depends ONLY on `acc.outcomeKey` and `v`
(never on `receipts` or `activeIssurim`), enabling exact stepwise simplification. -/
theorem combineStep_congr_outcomeKey
    (acc1 acc2 : PsakResult) (v : ScopedVerdict)
    (h : acc1.outcomeKey = acc2.outcomeKey) :
    (combineStep acc1 v).outcomeKey = (combineStep acc2 v).outcomeKey := by
  have hr : acc1.ruling = acc2.ruling := congrArg Prod.fst h
  have hb : acc1.posekBoundaries = acc2.posekBoundaries := congrArg Prod.snd h
  cases v <;> simp [combineStep, PsakResult.outcomeKey, hr, hb]

/-! ### Trace-Guided `DisputeTree` Monad (Eliminates $O(N \cdot 2^N)$ `allConfigs` Scanning)

Instead of pre-enumerating all $2^N$ global *shita* configurations upfront,
evaluators in `DisputeTree α` only branch on a `DisputeMeta` when control flow
actually consults that dispute. Unread disputes incur $O(1)$ cost, making
multi-Siman composition scale with the number of *active* disputes $k$ in a
given scenario rather than total library disputes $N$. -/

/-- Trace-guided decision tree over halachic *machlokes* (dispute) axes. -/
inductive DisputeTree (α : Type) where
  | leaf (val : α)
  | branch (dispute : DisputeMeta) (onTrue : DisputeTree α) (onFalse : DisputeTree α)
  deriving DecidableEq, Repr

/-- Query a single halachic *machlokes* axis lazily inside `DisputeTree`. -/
def DisputeTree.ask (d : DisputeMeta) : DisputeTree Bool :=
  .branch d (.leaf true) (.leaf false)

/-- Functor map over a `DisputeTree`. -/
def DisputeTree.map {α β : Type} (f : α → β) : DisputeTree α → DisputeTree β
  | .leaf a => .leaf (f a)
  | .branch d t e => .branch d (t.map f) (e.map f)

/-- Monadic bind over a `DisputeTree`. -/
def DisputeTree.bind {α β : Type} : DisputeTree α → (α → DisputeTree β) → DisputeTree β
  | .leaf a, f => f a
  | .branch d t e, f => .branch d (t.bind f) (e.bind f)

instance : Monad DisputeTree where
  pure := DisputeTree.leaf
  bind := DisputeTree.bind

/-- Number of internal *machlokes* decision nodes in a `DisputeTree` (`0` iff pure leaf). -/
def DisputeTree.branchCount {α : Type} : DisputeTree α → Nat
  | .leaf _ => 0
  | .branch _ t e => 1 + t.branchCount + e.branchCount

/-- Semantics of a `DisputeTree`: evaluate under any valuation `v : String → Bool`
mapping each `DisputeMeta.id` to its chosen boolean setting. -/
def DisputeTree.eval {α : Type} (v : String → Bool) : DisputeTree α → α
  | .leaf a => a
  | .branch d t e => if v d.id then t.eval v else e.eval v

@[simp] theorem DisputeTree.eval_leaf {α : Type} (v : String → Bool) (a : α) :
    (DisputeTree.leaf a).eval v = a := rfl

@[simp] theorem DisputeTree.eval_branch {α : Type} (v : String → Bool)
    (d : DisputeMeta) (t e : DisputeTree α) :
    (DisputeTree.branch d t e).eval v = if v d.id then t.eval v else e.eval v := rfl

@[simp] theorem DisputeTree.eval_ask (v : String → Bool) (d : DisputeMeta) :
    (DisputeTree.ask d).eval v = v d.id := by
  unfold DisputeTree.ask
  cases h : v d.id <;> simp [h]

@[simp] theorem DisputeTree.eval_map {α β : Type} (v : String → Bool) (f : α → β)
    (t : DisputeTree α) :
    (t.map f).eval v = f (t.eval v) := by
  induction t with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.map, DisputeTree.eval_branch]
    cases v d.id <;> simp [ihl, ihr]

@[simp] theorem DisputeTree.eval_bind {α β : Type} (v : String → Bool)
    (t : DisputeTree α) (f : α → DisputeTree β) :
    (t.bind f).eval v = (f (t.eval v)).eval v := by
  induction t with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.bind, DisputeTree.eval_branch]
    cases v d.id <;> simp [ihl, ihr]

@[simp] theorem DisputeTree.eval_pure {α : Type} (v : String → Bool) (a : α) :
    (pure a : DisputeTree α).eval v = a := rfl

/-- Lookup a previously decided dispute ID along the current tree path. -/
def lookupDispute (id : String) : List (String × Bool) → Option Bool
  | [] => none
  | (k, b) :: rest => if k == id then some b else lookupDispute id rest

private theorem lookupDispute_sound (v : String → Bool) (env : List (String × Bool))
    (h_env : ∀ p, p ∈ env → v p.1 = p.2) (id : String) (b : Bool)
    (h_lu : lookupDispute id env = some b) :
    v id = b := by
  induction env with
  | nil => simp [lookupDispute] at h_lu
  | cons hd tl ih =>
    rcases hd with ⟨k, b0⟩
    simp only [lookupDispute] at h_lu
    by_cases hk : (k == id) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h_lu
      have h_eq : k = id := beq_iff_eq.mp hk
      subst h_eq
      subst h_lu
      exact h_env (k, b0) (List.mem_cons_self ..)
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h_lu
      exact ih (fun p hp => h_env p (List.mem_cons_of_mem _ hp)) h_lu

/-- Eliminate repeated or inconsistent queries of the same `DisputeMeta.id`
along any root-to-leaf path, tracking prior branch assignments in `env`. -/
def DisputeTree.pruneWith {α : Type} (env : List (String × Bool)) :
    DisputeTree α → DisputeTree α
  | .leaf a => .leaf a
  | .branch d t e =>
    match lookupDispute d.id env with
    | some true  => t.pruneWith env
    | some false => e.pruneWith env
    | none       =>
      .branch d
        (t.pruneWith ((d.id, true) :: env))
        (e.pruneWith ((d.id, false) :: env))

/-- Soundness of path-consistency pruning: for any valuation consistent with `env`,
`pruneWith env` preserves `eval` identically. -/
theorem DisputeTree.pruneWith_eval {α : Type} (v : String → Bool)
    (env : List (String × Bool)) (h_env : ∀ p, p ∈ env → v p.1 = p.2)
    (t : DisputeTree α) :
    (t.pruneWith env).eval v = t.eval v := by
  induction t generalizing env with
  | leaf a => rfl
  | branch d l r ihl ihr =>
    unfold DisputeTree.pruneWith
    cases h_lu : lookupDispute d.id env with
    | some b =>
      have hv : v d.id = b := lookupDispute_sound v env h_env d.id b h_lu
      cases b
      · simp [hv, ihr env h_env]
      · simp [hv, ihl env h_env]
    | none =>
      simp only [DisputeTree.eval_branch]
      cases hv : v d.id
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ihr
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h_eq => subst h_eq; exact hv
        | inr h_tl => exact h_env p h_tl
      · simp only [↓reduceIte]
        apply ihl
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h_eq => subst h_eq; exact hv
        | inr h_tl => exact h_env p h_tl

/-- Structural equivalence of two `DisputeTree PsakResult` trees up to
`PsakResult.outcomeKey` (`ruling` and `posekBoundaries`). -/
def DisputeTree.sameOutcome : DisputeTree PsakResult → DisputeTree PsakResult → Bool
  | .leaf r1, .leaf r2 => r1.outcomeKey == r2.outcomeKey
  | .branch d1 t1 e1, .branch d2 t2 e2 =>
    d1.id == d2.id && t1.sameOutcome t2 && e1.sameOutcome e2
  | _, _ => false

theorem DisputeTree.sameOutcome_eval (t1 t2 : DisputeTree PsakResult)
    (h : t1.sameOutcome t2 = true) (v : String → Bool) :
    (t1.eval v).outcomeKey = (t2.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 =>
      simp only [DisputeTree.sameOutcome, beq_iff_eq] at h
      exact h
    | branch _ _ _ => simp [DisputeTree.sameOutcome] at h
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => simp [DisputeTree.sameOutcome] at h
    | branch d2 l2 r2 =>
      simp only [DisputeTree.sameOutcome, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hid, hl⟩, hr⟩
      simp only [DisputeTree.eval_branch, hid]
      cases v d2.id
      · exact ihr r2 hr
      · exact ihl l2 hl

/-- Append citations from `ys` not already present in `xs`, preserving order. -/
def appendUniqueCitations (xs ys : List Citation) : List Citation :=
  xs ++ ys.filter (fun c => !xs.contains c)

/-- Merge two subtrees known to have identical `outcomeKey`s:
- When an upstream `.assur` short-circuited a downstream dispute and both sides
  share unanimous upstream receipts (`!shared.isEmpty` and `r1.ruling ≠ .mutar`),
  retain ONLY those shared receipts (no leaked one-sided downstream citations).
- When both sides agree on `.mutar` OR agree on an `.assur` for differently worded
  reasons (`shared.isEmpty`), retain the deduplicated union of both sides' receipts
  so a collapsed ruling NEVER ends up with zero citations! -/
def DisputeTree.mergeReceipts :
    DisputeTree PsakResult → DisputeTree PsakResult → DisputeTree PsakResult
  | .leaf r1, .leaf r2 =>
    let shared := r1.receipts.filter (fun c => r2.receipts.contains c)
    let merged :=
      if r1.ruling == .mutar || shared.isEmpty then
        appendUniqueCitations r1.receipts r2.receipts
      else
        shared
    .leaf { r1 with receipts := merged }
  | .branch d1 t1 e1, .branch _ t2 e2 =>
    .branch d1 (t1.mergeReceipts t2) (e1.mergeReceipts e2)
  | t1, _ => t1

theorem DisputeTree.mergeReceipts_eval_outcomeKey
    (t1 t2 : DisputeTree PsakResult) (v : String → Bool) :
    ((t1.mergeReceipts t2).eval v).outcomeKey = (t1.eval v).outcomeKey := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 => rfl
    | branch _ _ _ => rfl
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => rfl
    | branch _ l2 r2 =>
      simp only [DisputeTree.mergeReceipts, DisputeTree.eval_branch]
      cases v d1.id
      · exact ihr r2
      · exact ihl l2

/-- Bottom-up reduction collapsing any *machlokes* branch whose `true` and `false`
subtrees yield identical `outcomeKey`s (`ruling` and `posekBoundaries`), keeping
only shared citation receipts across both collapsed sides. -/
def DisputeTree.reduce : DisputeTree PsakResult → DisputeTree PsakResult
  | .leaf r => .leaf r
  | .branch d t e =>
    let t' := t.reduce
    let e' := e.reduce
    if t'.sameOutcome e' then t'.mergeReceipts e' else .branch d t' e'

theorem DisputeTree.reduce_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree PsakResult) :
    (t.reduce.eval v).outcomeKey = (t.eval v).outcomeKey := by
  induction t with
  | leaf r => rfl
  | branch d l r ihl ihr =>
    simp only [DisputeTree.reduce, DisputeTree.eval_branch]
    cases h_same : l.reduce.sameOutcome r.reduce
    · simp only [Bool.false_eq_true, ↓reduceIte, DisputeTree.eval_branch]
      cases v d.id
      · exact ihr
      · exact ihl
    · simp only [↓reduceIte]
      rw [DisputeTree.mergeReceipts_eval_outcomeKey]
      cases v d.id
      · rw [DisputeTree.sameOutcome_eval l.reduce r.reduce h_same v]
        exact ihr
      · exact ihl

/-- Full trace-guided simplification: prune duplicate/contradictory dispute
queries along each path, then collapse insensitive branches bottom-up. -/
def DisputeTree.simplify (t : DisputeTree PsakResult) : DisputeTree PsakResult :=
  (t.pruneWith []).reduce

/-- **Exact Simplification Soundness:** `simplify` preserves `outcomeKey`
(`ruling` and `posekBoundaries`) for EVERY possible valuation `v : String → Bool`. -/
theorem DisputeTree.simplify_eval_outcomeKey (v : String → Bool)
    (t : DisputeTree PsakResult) :
    (t.simplify.eval v).outcomeKey = (t.eval v).outcomeKey := by
  unfold DisputeTree.simplify
  rw [DisputeTree.reduce_eval_outcomeKey]
  rw [DisputeTree.pruneWith_eval v [] (fun _ h => by cases h)]

/-- Flatten a simplified `DisputeTree PsakResult` into minimal path-sensitive
`HalachicPosition`s (1 unconditional position when the tree is a `.leaf`). -/
def DisputeTree.toPositions (assumps : List DisputeSide) :
    DisputeTree PsakResult → List HalachicPosition
  | .leaf r => [⟨assumps, r⟩]
  | .branch d onTrue onFalse =>
    onTrue.toPositions (assumps ++ [⟨d, true⟩]) ++
    onFalse.toPositions (assumps ++ [⟨d, false⟩])

/-- Compile any `DisputeTree PsakResult` into a uniform `HalachicResolution`. -/
def DisputeTree.toResolution (t : DisputeTree PsakResult) : HalachicResolution :=
  { positions := t.simplify.toPositions [] }

private theorem DisputeTree.toPositions_nonempty (assumps : List DisputeSide)
    (t : DisputeTree PsakResult) :
    t.toPositions assumps ≠ [] := by
  induction t generalizing assumps with
  | leaf r => simp [DisputeTree.toPositions]
  | branch d l r ihl _ =>
    simp only [DisputeTree.toPositions, ne_eq, List.append_eq_nil_iff, not_and]
    intro h
    exact absurd h (ihl _)

private theorem DisputeTree.toPositions_length_pos (assumps : List DisputeSide)
    (t : DisputeTree PsakResult) :
    1 ≤ (t.toPositions assumps).length := by
  have hne := DisputeTree.toPositions_nonempty assumps t
  cases h : t.toPositions assumps with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-- **Non-Emptiness Theorem:** `toResolution` ALWAYS returns at least one
halachic position (never an empty ruling list). -/
theorem DisputeTree.toResolution_nonempty (t : DisputeTree PsakResult) :
    t.toResolution.positions ≠ [] :=
  DisputeTree.toPositions_nonempty [] t.simplify

/-- **Unconditional *L'Kuli Alma* Characterization:** `t.toResolution.isKuliAlma = true`
if and only if `t.simplify` collapses to a single `.leaf r`. -/
theorem DisputeTree.toResolution_kuliAlma_iff_leaf (t : DisputeTree PsakResult) :
    t.toResolution.isKuliAlma = true ↔ ∃ r, t.simplify = .leaf r := by
  unfold DisputeTree.toResolution HalachicResolution.isKuliAlma
  cases hs : t.simplify with
  | leaf r =>
    simp [DisputeTree.toPositions]
  | branch d l r =>
    constructor
    · intro h_ka
      have hl : 1 ≤ (l.toPositions [⟨d, true⟩]).length :=
        DisputeTree.toPositions_length_pos _ l
      have hr : 1 ≤ (r.toPositions [⟨d, false⟩]).length :=
        DisputeTree.toPositions_length_pos _ r
      have hge2 : 2 ≤ ((DisputeTree.branch d l r).toPositions []).length := by
        simp only [DisputeTree.toPositions, List.length_append, List.nil_append]
        omega
      cases h_pos : (DisputeTree.branch d l r).toPositions [] with
      | nil => rw [h_pos] at hge2; simp at hge2
      | cons a rest =>
        cases rest with
        | nil => rw [h_pos] at hge2; simp at hge2
        | cons b rest' => simp [h_pos] at h_ka
    · intro ⟨_, h_eq⟩
      cases h_eq

/-- **Universal *L'Kuli Alma* Outcome Theorem (Arbitrary Library Size $N$):**
Whenever `t.toResolution.isKuliAlma = true`, BOTH `ruling` and `posekBoundaries`
(`outcomeKey`) are mathematically guaranteed to be IDENTICAL across EVERY
possible dispute valuation `v1, v2 : String → Bool` — without enumerating $2^N$
configurations! -/
theorem DisputeTree.toResolution_kuliAlma_universal_outcome
    (t : DisputeTree PsakResult)
    (h_kuli : t.toResolution.isKuliAlma = true)
    (v1 v2 : String → Bool) :
    (t.eval v1).outcomeKey = (t.eval v2).outcomeKey := by
  rcases (DisputeTree.toResolution_kuliAlma_iff_leaf t).mp h_kuli with ⟨r, h_leaf⟩
  rw [← DisputeTree.simplify_eval_outcomeKey v1 t,
      ← DisputeTree.simplify_eval_outcomeKey v2 t, h_leaf]
  rfl

/-- **Singleton *L'Kuli Alma* Theorem:** When `isKuliAlma = true`, `positions` is
an unconditional singleton `[⟨[], r⟩]` whose `outcomeKey` matches `t.eval v`
for every valuation `v`. -/
theorem DisputeTree.toResolution_kuliAlma_singleton
    (t : DisputeTree PsakResult)
    (h_kuli : t.toResolution.isKuliAlma = true) :
    ∃ r, t.toResolution.positions = [⟨[], r⟩] ∧
      ∀ v, r.outcomeKey = (t.eval v).outcomeKey := by
  rcases (DisputeTree.toResolution_kuliAlma_iff_leaf t).mp h_kuli with ⟨r, h_leaf⟩
  refine ⟨r, ?_, ?_⟩
  · simp [DisputeTree.toResolution, h_leaf, DisputeTree.toPositions]
  · intro v
    rw [← DisputeTree.simplify_eval_outcomeKey v t, h_leaf]
    rfl

/-- Compose a list of independent halachic module `DisputeTree ScopedVerdict`s
into one unified `DisputeTree PsakResult`, applying `.simplify` incrementally
at each fold step so once a *D'Oraisa* prohibition is established (without
new `PosekBoundary` splits), downstream irrelevant *machlokos* collapse
immediately instead of multiplying! -/
def combineVerdictTrees (vts : List (DisputeTree ScopedVerdict)) : DisputeTree PsakResult :=
  vts.foldl
    (fun accT vt => (accT.bind (fun acc => vt.map (combineStep acc))).simplify)
    (.leaf { ruling := .mutar
             activeIssurim := []
             posekBoundaries := []
             receipts := [] })

private theorem foldl_combineVerdictTrees_eval_outcomeKey
    (v : String → Bool)
    (accT : DisputeTree PsakResult)
    (acc0 : PsakResult)
    (h_acc : (accT.eval v).outcomeKey = acc0.outcomeKey)
    (vts : List (DisputeTree ScopedVerdict)) :
    ((vts.foldl (fun t vt => (t.bind (fun acc => vt.map (combineStep acc))).simplify) accT).eval v).outcomeKey =
    ((vts.map (·.eval v)).foldl combineStep acc0).outcomeKey := by
  induction vts generalizing accT acc0 with
  | nil => exact h_acc
  | cons vt rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    rw [DisputeTree.simplify_eval_outcomeKey, DisputeTree.eval_bind, DisputeTree.eval_map]
    exact combineStep_congr_outcomeKey (accT.eval v) acc0 (vt.eval v) h_acc

/-- **Compositional Multi-Module Soundness Theorem:**
Stepwise-simplified `combineVerdictTrees` produces the EXACT same `outcomeKey`
(`ruling` and `posekBoundaries`) as evaluating each module under `v` and merging
via `combineVerdicts` — for EVERY valuation `v` and ANY number of modules! -/
theorem combineVerdictTrees_eval_outcomeKey
    (v : String → Bool)
    (vts : List (DisputeTree ScopedVerdict)) :
    ((combineVerdictTrees vts).eval v).outcomeKey =
    (combineVerdicts (vts.map (·.eval v))).outcomeKey :=
  foldl_combineVerdictTrees_eval_outcomeKey v _ _ rfl vts

/-- **Universal Multi-Module *D'Oraisa* Safety Theorem (for `DisputeTree`):**
If ANY module in `vts` produces a `.doraisa` floor ruling under `v`, then
`combineVerdictTrees vts` is guaranteed to rule `.assur .doraisa` under `v`. -/
theorem combineVerdictTrees_preserves_doraisa_floor
    (v : String → Bool)
    (vts : List (DisputeTree ScopedVerdict))
    (vt0 : DisputeTree ScopedVerdict)
    (h_mem : vt0 ∈ vts)
    (h_dor : (vt0.eval v).floorRuling = .assur .doraisa) :
    ((combineVerdictTrees vts).eval v).ruling = .assur .doraisa := by
  have h_key := congrArg Prod.fst (combineVerdictTrees_eval_outcomeKey v vts)
  dsimp only [PsakResult.outcomeKey] at h_key
  rw [h_key]
  exact combineVerdicts_preserves_doraisa_floor (vts.map (·.eval v)) (vt0.eval v)
    (List.mem_map_of_mem h_mem) h_dor

/-- **Stepwise Lattice Short-Circuiting Theorem:**
Once a *D'Oraisa* floor ruling is already established in a pure leaf `acc`,
combining a downstream disputed module (`branch d (.leaf vT) (.leaf vF)`) that
adds no `PosekBoundary` collapses IMMEDIATELY back to a pure leaf (`branchCount = 0`)
instead of branching! -/
theorem combineVerdictTrees_doraisa_short_circuits_branch
    (acc : PsakResult) (h_dor : acc.ruling = .assur .doraisa)
    (d : DisputeMeta) (vT vF : ScopedVerdict)
    (h_noB_T : ∀ iss f q c, vT ≠ .needsPosek iss f q c)
    (h_noB_F : ∀ iss f q c, vF ≠ .needsPosek iss f q c) :
    (((DisputeTree.leaf acc).bind
        (fun a => (DisputeTree.branch d (.leaf vT) (.leaf vF)).map (combineStep a))).simplify).branchCount = 0 := by
  have h_bT : (combineStep acc vT).posekBoundaries = acc.posekBoundaries := by
    cases vT with
    | notApplicable _ _ => rfl
    | applies _ _ _ => rfl
    | needsPosek iss f q c => exact False.elim (h_noB_T iss f q c rfl)
  have h_bF : (combineStep acc vF).posekBoundaries = acc.posekBoundaries := by
    cases vF with
    | notApplicable _ _ => rfl
    | applies _ _ _ => rfl
    | needsPosek iss f q c => exact False.elim (h_noB_F iss f q c rfl)
  have h_rT : (combineStep acc vT).ruling = .assur .doraisa := by
    simp [combineStep, h_dor, Ruling.combine_doraisa_left]
  have h_rF : (combineStep acc vF).ruling = .assur .doraisa := by
    simp [combineStep, h_dor, Ruling.combine_doraisa_left]
  have h_eq : (combineStep acc vT).outcomeKey = (combineStep acc vF).outcomeKey := by
    simp only [PsakResult.outcomeKey, h_rT, h_rF, h_bT, h_bF]
  simp only [DisputeTree.bind, DisputeTree.map, DisputeTree.simplify, DisputeTree.pruneWith,
             lookupDispute, DisputeTree.reduce, DisputeTree.sameOutcome, h_eq,
             beq_self_eq_true, ↓reduceIte, DisputeTree.mergeReceipts, DisputeTree.branchCount]

/-- Structural invariant: every leaf in a `DisputeTree PsakResult` carries at
least one citation receipt. -/
def DisputeTree.allLeavesHaveReceipts : DisputeTree PsakResult → Prop
  | .leaf r => r.receipts ≠ []
  | .branch _ t e => t.allLeavesHaveReceipts ∧ e.allLeavesHaveReceipts

private theorem appendUniqueCitations_ne_nil (xs ys : List Citation) (h : xs ≠ []) :
    appendUniqueCitations xs ys ≠ [] := by
  unfold appendUniqueCitations
  intro hnil
  exact h (List.append_eq_nil_iff.mp hnil).1

private theorem DisputeTree.mergeReceipts_preserves_receipts
    (t1 t2 : DisputeTree PsakResult)
    (h : t1.allLeavesHaveReceipts) :
    (t1.mergeReceipts t2).allLeavesHaveReceipts := by
  induction t1 generalizing t2 with
  | leaf r1 =>
    cases t2 with
    | leaf r2 =>
      unfold DisputeTree.mergeReceipts DisputeTree.allLeavesHaveReceipts
      dsimp only
      split
      · exact appendUniqueCitations_ne_nil r1.receipts r2.receipts h
      · rename_i h_else
        intro hnil
        rw [hnil] at h_else
        simp at h_else
    | branch _ _ _ => exact h
  | branch d1 l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => exact h
    | branch _ l2 r2 => exact ⟨ihl l2 h.1, ihr r2 h.2⟩

private theorem DisputeTree.pruneWith_preserves_receipts
    (env : List (String × Bool)) (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    (t.pruneWith env).allLeavesHaveReceipts := by
  induction t generalizing env with
  | leaf r => exact h
  | branch d l r ihl ihr =>
    unfold DisputeTree.pruneWith
    cases lookupDispute d.id env with
    | some b =>
      cases b
      · exact ihr env h.2
      · exact ihl env h.1
    | none =>
      exact ⟨ihl _ h.1, ihr _ h.2⟩

private theorem DisputeTree.reduce_preserves_receipts
    (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    t.reduce.allLeavesHaveReceipts := by
  induction t with
  | leaf r => exact h
  | branch d l r ihl ihr =>
    unfold DisputeTree.reduce
    dsimp only
    split
    · exact DisputeTree.mergeReceipts_preserves_receipts _ _ (ihl h.1)
    · exact ⟨ihl h.1, ihr h.2⟩

private theorem DisputeTree.simplify_preserves_receipts
    (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    t.simplify.allLeavesHaveReceipts :=
  DisputeTree.reduce_preserves_receipts _ (DisputeTree.pruneWith_preserves_receipts [] t h)

private theorem DisputeTree.map_combineStep_has_receipts
    (acc : PsakResult) (vt : DisputeTree ScopedVerdict) :
    (vt.map (combineStep acc)).allLeavesHaveReceipts := by
  induction vt with
  | leaf v =>
    simp [DisputeTree.map, DisputeTree.allLeavesHaveReceipts, combineStep]
  | branch d l r ihl ihr =>
    exact ⟨ihl, ihr⟩

private theorem DisputeTree.bind_has_receipts
    (t : DisputeTree PsakResult) (f : PsakResult → DisputeTree PsakResult)
    (hf : ∀ a, (f a).allLeavesHaveReceipts) :
    (t.bind f).allLeavesHaveReceipts := by
  induction t with
  | leaf a => exact hf a
  | branch d l r ihl ihr => exact ⟨ihl, ihr⟩

private theorem DisputeTree.toPositions_preserves_receipts
    (assumps : List DisputeSide) (t : DisputeTree PsakResult)
    (h : t.allLeavesHaveReceipts) :
    ∀ p ∈ t.toPositions assumps, p.result.receipts ≠ [] := by
  induction t generalizing assumps with
  | leaf r =>
    intro p hp
    simp only [DisputeTree.toPositions, List.mem_singleton] at hp
    subst hp
    exact h
  | branch d l r ihl ihr =>
    intro p hp
    simp only [DisputeTree.toPositions, List.mem_append] at hp
    cases hp with
    | inl hl => exact ihl _ h.1 p hl
    | inr hr => exact ihr _ h.2 p hr

private theorem foldl_combineVerdictTrees_has_receipts
    (accT : DisputeTree PsakResult)
    (h_acc : accT.allLeavesHaveReceipts)
    (vts : List (DisputeTree ScopedVerdict)) :
    (vts.foldl (fun t vt => (t.bind (fun acc => vt.map (combineStep acc))).simplify) accT).allLeavesHaveReceipts := by
  induction vts generalizing accT with
  | nil => exact h_acc
  | cons vt rest ih =>
    simp only [List.foldl_cons]
    apply ih
    apply DisputeTree.simplify_preserves_receipts
    exact DisputeTree.bind_has_receipts accT _ (fun a => DisputeTree.map_combineStep_has_receipts a vt)

/-- **Universal Non-Empty Citation Invariant (Eliminates Zero-Citation Rulings):**
Whenever at least one halachic module is evaluated (`vts ≠ []`), EVERY position
in `(combineVerdictTrees vts).toResolution.positions` is mathematically
guaranteed to carry at least one citation receipt (`p.result.receipts ≠ []`)! -/
theorem combineVerdictTrees_nonempty_receipts
    (vts : List (DisputeTree ScopedVerdict))
    (h_nonempty : vts ≠ []) :
    ∀ p ∈ (combineVerdictTrees vts).toResolution.positions, p.result.receipts ≠ [] := by
  cases vts with
  | nil => exact absurd rfl h_nonempty
  | cons vt rest =>
    unfold DisputeTree.toResolution
    apply DisputeTree.toPositions_preserves_receipts
    apply DisputeTree.simplify_preserves_receipts
    unfold combineVerdictTrees
    simp only [List.foldl_cons]
    apply foldl_combineVerdictTrees_has_receipts
    apply DisputeTree.simplify_preserves_receipts
    exact DisputeTree.bind_has_receipts _ _ (fun a => DisputeTree.map_combineStep_has_receipts a vt)

/-! ## 3. Epistemic States & Generic *Sfek Sfeika* (Shach YD 110) -/

/-- Epistemic status of a factual or halachic proposition. -/
inductive Epistemic where
  | vadaiTrue
  | vadaiFalse
  | safek
  deriving DecidableEq, Repr

/-- A single doubt branch parameterized over an extensible `Ground` type
(so each tractate/Siman defines its own grounds without modifying `Core`). -/
structure SafekBranch (Ground : Type) where
  label : String
  status : Epistemic
  ground : Ground
  resolvesToMutar : Bool
  deriving DecidableEq, Repr

/-- Constructive proof witness that two doubts form a halachically valid
*Sfek Sfeika* under *Shach* YD 110:
- Both doubts are genuinely unresolved (`status = .safek`).
- Each lenient branch suffices independently to permit.
- Distinct grounds (`ground₁ ≠ ground₂`, forbidding *Shem Echad*).
- Coherent / non-contradictory (`branchesCoherent = true`, forbidding *Trei d'Satrei Ahadei*).
- Not trivially verifiable beforehand (`easilyCheckableBeforehand = false`, *Ein Efshar L'varer*). -/
structure SfekSfeikaWitness
    (Ground : Type)
    (easilyCheckableBeforehand : Bool)
    (branchesCoherent : Bool) where
  safek1 : SafekBranch Ground
  safek2 : SafekBranch Ground
  h_s1_safek : safek1.status = .safek
  h_s2_safek : safek2.status = .safek
  h_s1_permits : safek1.resolvesToMutar = true
  h_s2_permits : safek2.resolvesToMutar = true
  h_distinct_grounds : safek1.ground ≠ safek2.ground
  h_coherent : branchesCoherent = true
  h_not_checkable : easilyCheckableBeforehand = false

/-- Shach YD 110 Invariant 1 (*Efshar L'varer*). -/
theorem efshar_levarer_blocks_sfek_sfeika
    {G : Type} {coh : Bool}
    (w : SfekSfeikaWitness G true coh) : False := by
  cases w.h_not_checkable

/-- Shach YD 110 Invariant 2 (*Shem Echad*). -/
theorem shem_echad_blocks_sfek_sfeika
    {G : Type} {chk coh : Bool}
    (w : SfekSfeikaWitness G chk coh)
    (h_same : w.safek1.ground = w.safek2.ground) : False :=
  w.h_distinct_grounds h_same

/-- Shach YD 110 Invariant 3 (*Trei d'Satrei Ahadei* — mutually contradictory doubts). -/
theorem satrei_ahadei_blocks_sfek_sfeika
    {G : Type} {chk : Bool}
    (w : SfekSfeikaWitness G chk false) : False := by
  cases w.h_coherent

/-- Shach YD 110 Invariant 4: A certainty (`vadaiFalse`) collapses the *Sfek Sfeika*. -/
theorem vadai_branch_blocks_sfek_sfeika
    {G : Type} {chk coh : Bool}
    (w : SfekSfeikaWitness G chk coh)
    (h_vadai : w.safek1.status = .vadaiFalse) : False := by
  rw [w.h_s1_safek] at h_vadai
  nomatch h_vadai

/-! ### Level-3 *Lomdus* Preview: *Sfek Sfeika* as *Rov* (Outcome-Space Derivation)

Under the *Shach* / *R' Shimon Shkop* (*Sha'arei Yosher*) explanation of *Sfek Sfeika*
as a form of *Rov* (majority):
- Two **independent** doubts generate 4 equally weighted epistemic worlds `(b1, b2) : Bool × Bool`.
  If `b1 = true` permits OR `b2 = true` permits, then **3 of 4 worlds** are permitted
  (`permitted > forbidden`, a strict majority!).
- Two doubts of the **same ground** (*Shem Echad*, so `b2 = b1`) collapse to the 2 diagonal
  worlds `(true, true)` and `(false, false)`: **1 permitted vs. 1 forbidden** — NO majority!
-/

/-- All 4 epistemic worlds for two independent boolean propositions. -/
def independentWorlds : List (Bool × Bool) :=
  [(true, true), (true, false), (false, true), (false, false)]

/-- The 2 collapsed epistemic worlds when both doubts share the exact same underlying fact (*Shem Echad*). -/
def sameGroundWorlds : List (Bool × Bool) :=
  [(true, true), (false, false)]

/-- Count of worlds where at least one lenient branch holds (`b1 || b2`). -/
def countPermittedWorlds (worlds : List (Bool × Bool)) : Nat :=
  (worlds.filter (fun p => p.1 || p.2)).length

/-- Count of worlds where neither lenient branch holds (`!(b1 || b2)`). -/
def countForbiddenWorlds (worlds : List (Bool × Bool)) : Nat :=
  (worlds.filter (fun p => !(p.1 || p.2))).length

/-- **Lomdus Theorem (*Sfek Sfeika M'Ta'am Rov*):**
Independent doubts yield a strict majority of permitted worlds (3 > 1),
whereas *Shem Echad* yields a 1-to-1 tie (no majority)! -/
theorem sfek_sfeika_rov_vs_shem_echad :
    countPermittedWorlds independentWorlds > countForbiddenWorlds independentWorlds ∧
    ¬ (countPermittedWorlds sameGroundWorlds > countForbiddenWorlds sameGroundWorlds) := by
  decide

/-! ## 4. Parameterized Meta-Halachic Rules & Cross-Torah Principles -/

/-- Meta-halachic rule resolving an unresolved single doubt in a *D'Oraisa* law. -/
class SafekDoraisaRule where
  onSafekDoraisa : Ruling

/-- Meta-halachic rule resolving an unresolved single doubt in a *D'Rabbanan* law. -/
class SafekDerabananRule where
  onSafekDerabanan : Ruling

/-- Standard Talmudic canon (Beitzah 3b): *Safek D'Oraisa L'Chumra*. -/
@[instance_reducible]
def safekDoraisaLechumra : SafekDoraisaRule :=
  { onSafekDoraisa := .assur .doraisa }

/-- Standard Talmudic canon (Beitzah 3b): *Safek D'Rabbanan L'Kula*. -/
@[instance_reducible]
def safekDerabananLekula : SafekDerabananRule :=
  { onSafekDerabanan := .mutar }

/-- Resolve a single unresolved doubt according to its normative tier. -/
def resolveSingleSafek
    [dOr : SafekDoraisaRule]
    [dRab : SafekDerabananRule]
    (tier : NormTier) : Ruling :=
  match tier with
  | .doraisa => dOr.onSafekDoraisa
  | .derabanan => dRab.onSafekDerabanan

/-- Parameterized meta-rule: Does *Mar'is Ayin* apply when the resembled case is
only *Assur D'Rabbanan*? (Rema YD 87:3 holds `false`: *ein mar'is ayin b'derabanan*.) -/
class MarisAyinOnDerabananRule where
  appliesOnDerabanan : Bool

/-- Standard Rema YD 87:3 rule: *Ein Mar'is Ayin b'Derabanan*. -/
scoped instance instEinMarisAyinBderabanan : MarisAyinOnDerabananRule := ⟨false⟩

/-- General rule of *Mar'is Ayin* (shared across YD 66:9 fish blood, Rema YD 87:3
almond milk, YD 87:4 human milk, etc.):
- `resembledRuling`: what the dish looks like to an onlooker.
- `hasHeker`: whether a visible distinguishing marker is present.
- `hekerEffective`: whether Chazal accepted a *heker* for this case (e.g., `true`
  for almonds in YD 87:3 and fish scales in YD 66:9; `false` for human milk in YD 87:4). -/
def applyMarisAyin
    [maRule : MarisAyinOnDerabananRule]
    (baseRuling : Ruling)
    (resembledRuling : Option Ruling)
    (hasHeker : Bool)
    (hekerEffective : Bool := true) : Ruling :=
  match baseRuling with
  | .assur tier => .assur tier
  | .mutar =>
    let triggered : Bool :=
      match resembledRuling with
      | some (.assur .doraisa) => true
      | some (.assur .derabanan) => maRule.appliesOnDerabanan
      | _ => false
    if triggered then
      if hasHeker && hekerEffective then .mutar else .assur .derabanan
    else
      .mutar

/-- Universal theorem: Under *Ein Mar'is Ayin b'Derabanan* (`false`),
resembling a *D'Rabbanan* case never triggers *Mar'is Ayin*. -/
theorem no_maris_ayin_on_derabanan
    [maRule : MarisAyinOnDerabananRule]
    (h_ein : maRule.appliesOnDerabanan = false)
    (hasHeker hekerEffective : Bool) :
    applyMarisAyin .mutar (some (.assur .derabanan)) hasHeker hekerEffective = .mutar := by
  simp [applyMarisAyin, h_ein]

/-- Universal theorem: When a *heker* is accepted (`hekerEffective = true`) and
present (`hasHeker = true`), *Mar'is Ayin* is always resolved. -/
theorem effective_heker_resolves_maris_ayin
    [MarisAyinOnDerabananRule]
    (resembled : Option Ruling) :
    applyMarisAyin .mutar resembled true true = .mutar := by
  cases resembled with
  | none => rfl
  | some r =>
    cases r with
    | mutar => rfl
    | assur t =>
      cases t <;> simp [applyMarisAyin]

/-! ## 5. Exact Arithmetic *Bitul b'Shishim*, *Davar HaMa'amid* & *Zeh V'Zeh Gorem* -/

/-- Exact 60x volume nullification predicate (*Bitul b'Shishim*):
true iff there is zero forbidden volume OR `permittedVol ≥ 60 * forbiddenVol`.
Using exact `Nat` units avoids floating-point bugs and enables arithmetic proofs. -/
def hasSixtyFold (permittedVol forbiddenVol : Nat) : Bool :=
  (forbiddenVol == 0) || decide (permittedVol ≥ 60 * forbiddenVol)

/-- Exact arithmetic theorem: Adding more permitted volume can never break 60x nullification. -/
theorem adding_permitted_preserves_sixty_fold
    (perm extra forb : Nat)
    (h : hasSixtyFold perm forb = true) :
    hasSixtyFold (perm + extra) forb = true := by
  unfold hasSixtyFold at *
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  cases h with
  | inl h0 => exact Or.inl h0
  | inr hge => exact Or.inr (by omega)

/-- Exact arithmetic theorem: 60× ratio is strictly violated whenever
`0 < forbiddenVol` and `permittedVol < 60 * forbiddenVol`. -/
theorem below_sixty_fold_fails_bitul
    (perm forb : Nat)
    (h_pos : 0 < forb)
    (h_lt : perm < 60 * forb) :
    hasSixtyFold perm forb = false := by
  unfold hasSixtyFold
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  constructor <;> omega

/-- Universal *Davar HaMa'amid* + *Zeh V'Zeh Gorem* evaluator using exact volumes:
- If `forbiddenVol = 0`, nothing forbidden is present → `.mutar`.
- If an intrinsically forbidden agent (`agentIsIntrinsicallyAssur = true`) is the
  **sole** active coagulant (`isActiveMaamid = true`, `hasPermittedCoagulantAlso = false`),
  it is NEVER nullified, even in 1000× volume (*Davar HaMa'amid Lo Batel*).
- If a permitted coagulant also acts (*Zeh V'Zeh Gorem*, Rema YD 87:11), standard
  60× *bitul* is restored! -/
def applyMaamidAndBitul
    (agentIsIntrinsicallyAssur : Bool)
    (isActiveMaamid : Bool)
    (hasPermittedCoagulantAlso : Bool)
    (permittedVol forbiddenVol : Nat)
    (tierIfForbidden : NormTier) : Ruling :=
  if forbiddenVol == 0 then
    .mutar
  else if agentIsIntrinsicallyAssur && isActiveMaamid && (!hasPermittedCoagulantAlso) then
    .assur tierIfForbidden
  else if hasSixtyFold permittedVol forbiddenVol then
    .mutar
  else
    .assur tierIfForbidden

/-- Universal theorem (*Davar HaMa'amid Lo Batel*): Any non-zero intrinsically
forbidden sole coagulant forbids even when `permittedVol = 1000 * forbiddenVol` (or ANY volume!). -/
theorem sole_assur_maamid_never_nullified
    (perm forb : Nat) (h_pos : 0 < forb) (t : NormTier) :
    applyMaamidAndBitul true true false perm forb t = .assur t := by
  unfold applyMaamidAndBitul
  have h_ne : (forb == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [h_ne]

/-- Universal theorem (*Zeh V'Zeh Gorem*, Rema YD 87:11): When a permitted
coagulant acts alongside the forbidden one and `perm ≥ 60 * forb`, nullification succeeds. -/
theorem zeh_vezeh_gorem_restores_bitul
    (isAssur isMaamid : Bool)
    (perm forb : Nat)
    (h_60 : perm ≥ 60 * forb)
    (t : NormTier) :
    applyMaamidAndBitul isAssur isMaamid true perm forb t = .mutar := by
  unfold applyMaamidAndBitul
  by_cases h0 : forb = 0
  · simp [h0]
  · have h_ne : (forb == 0) = false := by simp [h0]
    have h_sf : hasSixtyFold perm forb = true := by
      unfold hasSixtyFold
      simp [h_60]
    simp [h_ne, h_sf]

/-- Universal theorem (Kosher *Ma'amid*, YD 87:11): A coagulant that is NOT
intrinsically forbidden (e.g., kosher slaughtered stomach skin) IS nullified
in 60× even as the sole coagulant. -/
theorem kosher_maamid_nullified_in_60x
    (isMaamid hasPermitted : Bool)
    (perm forb : Nat)
    (h_60 : perm ≥ 60 * forb)
    (t : NormTier) :
    applyMaamidAndBitul false isMaamid hasPermitted perm forb t = .mutar := by
  unfold applyMaamidAndBitul
  by_cases h0 : forb = 0
  · simp [h0]
  · have h_ne : (forb == 0) = false := by simp [h0]
    have h_sf : hasSixtyFold perm forb = true := by
      unfold hasSixtyFold
      simp [h_60]
    simp [h_ne, h_sf]

end HalachaLib
