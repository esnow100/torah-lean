import HalachaLib.Core
import HalachaLib.Ontology
import HalachaLib.Text.Ontology
import HalachaLib.YorehDeah.Siman98
import HalachaLib.YorehDeah.Siman99
import HalachaLib.YorehDeah.Siman100
import HalachaLib.YorehDeah.Siman101

/-!
# `HalachaLib.Pipelines.PotBitul` — Cross-Siman Multi-Ingredient Pot *Bitul* Pipeline (YD 98–101)

Thin cross-Siman orchestration pipeline composing four standalone 1-Siman-per-file modules
(defining NO new halachic law—only orchestrating their rules in halachic priority order):
- `HalachaLib.YorehDeah.Siman98` — 60× *Bitul b'Shishim* ratio (`SA YD 98:1`)
- `HalachaLib.YorehDeah.Siman99` — *Ein Mevatlin Issur L'Chatchila* & *Sole Ma'amid* (`SA YD 99:5 / 87:11`)
- `HalachaLib.YorehDeah.Siman100` — *Beryah Lo Batlah* (`SA YD 100:1`)
- `HalachaLib.YorehDeah.Siman101` — *Chatichah Ha'Re'uyah L'Hiskabed / Davar Chashuv* (`SA & Rema YD 101:1`)

Priority order:
1. No positive-volume forbidden ingredients → `.noForbidden` (`Siman98`)
2. Permitted volume `< 60 ×` forbidden volume → `.belowSixtyFold` across all forbidden items (`Siman98`)
3. Non-nullifiable lock (`Beryah` `Siman100` → `Davar Chashuv` `Siman101` → `Sole Ma'amid` `Siman99`),
   strictly attributing `IssurId` and `NormTier` to `lockedItems`
4. *Ein Mevatlin Issur L'Chatchila* (`Siman99`)
5. *Bitul b'Shishim* permitted *b'dieved* (`Siman98`)
-/

namespace HalachaLib.Pipelines.PotBitul

open HalachaLib
open HalachaLib.YorehDeah

/-! ## 1. Cross-Siman Lock Orchestration & Pure Outcome Composition -/

/-- Non-nullifiable lock preventing 60× *Bitul* (composing YD 100:1, 101:1, and 87:11 / 99). -/
inductive NonNullifiableLock where
  | beryah
  | davarChashuv
  | soleMaamid
  deriving DecidableEq, Repr

/-- Detect the highest-priority non-nullifiable lock among positive-volume forbidden items
by orchestrating `Siman100`, `Siman101`, and `Siman99`. -/
def detectLock (forbItems : List PotIngredient) : Option NonNullifiableLock :=
  if Siman100.hasBeryahLock forbItems then
    some .beryah
  else if Siman101.hasDavarChashuvLock forbItems then
    some .davarChashuv
  else if Siman99.hasSoleMaamidLock forbItems then
    some .soleMaamid
  else
    none

/-- Filter positive-volume forbidden items strictly to those carrying the active non-nullifiable lock
by delegating to `Siman100`, `Siman101`, or `Siman99`. -/
def lockedItems (forbItems : List PotIngredient) : NonNullifiableLock → List PotIngredient
  | .beryah       => Siman100.beryahLockedItems forbItems
  | .davarChashuv => Siman101.davarChashuvLockedItems forbItems
  | .soleMaamid   => Siman99.soleMaamidLockedItems forbItems

/-- Pure halachic outcome for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
inductive PotBitulOutcome where
  | noForbidden
  | belowSixtyFold (iss : Option IssurId) (tier : NormTier)
  | lockedBy (iss : Option IssurId) (tier : NormTier) (lock : NonNullifiableLock)
  | einMevatlin (iss : Option IssurId)
  | bitulOk (iss : Option IssurId)
  deriving DecidableEq, Repr

/-- Pure evaluation of a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101).
Orchestrates `Siman98` (`< 60×` first), then `Siman100`/`Siman101`/`Siman99` locks (attributing
strictly to `lockedItems`), then `Siman99` *Ein Mevatlin*. -/
def evalCookedPotBitulOutcome (pot : CookedPot) : PotBitulOutcome :=
  match Siman98.evalBitulRatioOutcome pot.ingredients with
  | .noForbidden =>
    .noForbidden
  | .belowSixtyFold iss tier =>
    .belowSixtyFold iss tier
  | .sixtyFoldMet iss =>
    let forbItems := Siman98.positiveForbiddenItems pot.ingredients
    match detectLock forbItems with
    | some lock =>
      let locked := lockedItems forbItems lock
      .lockedBy (primaryForbiddenIssur? locked) (strictestForbiddenTier locked) lock
    | none =>
      match Siman99.evalEinMevatlinOutcome pot.intentionalNullification pot.ctx with
      | .forbiddenEinMevatlin => .einMevatlin iss
      | .permittedBdieved     => .bitulOk iss

/-- Pure functional entrypoint for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def evalPotBitulOutcome
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : PotBitulOutcome :=
  evalCookedPotBitulOutcome ⟨pot, intentional, ctx⟩

/-! ## 2. Display Helpers, Scope Cards & Citation Adapters -/

def PotIngredient.pretty (x : PotIngredient) : String :=
  let locks : List String :=
    (if x.isBeryah then ["Beryah"] else []) ++
    (if x.isDavarChashuv then ["Davar Chashuv"] else []) ++
    (if x.isSoleMaamid then ["Sole Ma'amid"] else [])
  let lockStr := if locks.isEmpty then "" else s!" [{String.intercalate ", " locks}]"
  s!"{x.name} ({x.volume} units; {x.status.pretty}{lockStr})"

/-- Primary `IssurId` among forbidden ingredients (defaults to `.custom "Taaruvos"` if none). -/
def primaryForbiddenIssur (xs : List PotIngredient) : IssurId :=
  (primaryForbiddenIssur? xs).getD (.custom "Taaruvos")

def potBitulCheckedDomains : List String :=
  [ "Ta'aruvos & Bitul b'Shishim (SA YD 98–101)" ]

def potBitulUncheckedDomains : List String :=
  [ "Shechita & Treifos (SA YD 1–60)"
  , "Basar B'Chalav & Mar'is Ayin (SA & Rema YD 87:1–9)"
  , "Chanan — Chatichah Na'asis Neveilah (SA & Rema YD 92:1–4)"
  , "Utensil Bliyos & Nat bar Nat (SA YD 95–96, 103)"
  , "Tola'im / Insects & Bedikas Tola'im (SA YD 84)"
  , "Bishul Akum, Chalav Akum & Tevilas Keilim (SA YD 113–120)" ]

def potBitulAssumedMetzius : List String :=
  [ "All ingredient volumes are measured accurately in identical units."
  , "Non-nullifiable flags (Beryah, Davar Chashuv, Sole Ma'amid) reflect verified physical metzius."
  , "No unlisted forbidden ingredients or utensil bliyos are present." ]

/-- Render a multi-ingredient pot scenario into deterministic `PsakReceipt.scenarioFacts`. -/
def potToScenarioFacts
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    List (String × String) :=
  let permV := totalPermittedVol pot
  let forbV := totalForbiddenVol pot
  let forbItems := Siman98.positiveForbiddenItems pot
  let forbVolStr :=
    match detectLock forbItems with
    | some _ =>
      if Siman98.meetsSixtyFold permV forbV then
        s!"{forbV} units (non-nullifiable lock active)"
      else
        s!"{forbV} units (60x threshold = {60 * forbV}; non-nullifiable lock also active)"
    | none =>
      s!"{forbV} units (60x threshold = {60 * forbV})"
  [ ("Pot Ingredients", String.intercalate "; " (pot.map PotIngredient.pretty))
  , ("Total Permitted Volume", s!"{permV} units")
  , ("Total Forbidden Volume", forbVolStr)
  , ("Context", ctx.pretty)
  , ("Intentional Nullification (Ein Mevatlin)", if intentional then "Yes" else "No") ]

/-- Verdict emitted when a non-nullifiable lock prevents *Bitul b'Shishim*, delegating
directly to `Siman100`, `Siman101`, and `Siman99`. -/
def evalLockVerdict (iss : IssurId) (tier : NormTier) : NonNullifiableLock → ScopedVerdict
  | .beryah       => Siman100.Seif01.evalBeryahLockVerdict iss tier
  | .davarChashuv => Siman101.Seif01.evalDavarChashuvLockVerdict iss tier
  | .soleMaamid   => Siman99.Seif05.evalSoleMaamidLockVerdict iss tier

/-- Citation-bearing evaluation of a multi-ingredient `CookedPot` under *Bitul b'Shishim* (SA YD 98–101). -/
def evalCookedPotBitul (pot : CookedPot) : ScopedVerdict :=
  let permV := totalPermittedVol pot.ingredients
  let forbV := totalForbiddenVol pot.ingredients
  match evalCookedPotBitulOutcome pot with
  | .noForbidden =>
    .notApplicable (.custom "Taaruvos") Siman98.anchorYD98_no_issur.toCitation
  | .belowSixtyFold iss tier =>
    .applies (iss.getD (.custom "Taaruvos")) tier
      ⟨Siman98.anchorYD98_1_below_60.ref,
       s!"Insufficient volume for 60x bitul: permitted volume {permV} < 60 * forbidden volume {forbV}"⟩
  | .lockedBy iss tier lock =>
    evalLockVerdict (iss.getD (.custom "Taaruvos")) tier lock
  | .einMevatlin iss =>
    .applies (iss.getD (.custom "Taaruvos")) .derabanan Siman99.anchorYD99_5_ein_mevatlin.toCitation
  | .bitulOk iss =>
    .notApplicable (iss.getD (.custom "Taaruvos"))
      ⟨Siman98.anchorYD98_1_bitul_ok.ref,
       s!"Nullified in 60x (Bitul b'Shishim): permitted volume {permV} >= 60 * forbidden volume {forbV}"⟩

/-- Functional entrypoint for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def evalPotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : ScopedVerdict :=
  evalCookedPotBitul ⟨pot, intentional, ctx⟩

/-! ## 3. Constructive `Type`-Valued Derivation (`PotBitulDeriv`) & 4-Part `PsakReceipt` -/

/-- Emit distinct `IssurFinding`s for every forbidden item in `items`, preserving
all active *shemos issur* and fine-grained `ProhibitionSeverity` rungs (e.g., BOTH
`Ma'achalos Asuros [Lav]` AND `Dam [Kares]`). -/
def findingsForPotItems (items : List PotIngredient) (anchor : SourceAnchor) : List IssurFinding :=
  (items.filterMap fun x =>
    match x.status with
    | .permitted => none
    | .forbidden iss tier => some ⟨iss, issurSeverityForPot iss tier, anchor⟩).eraseDups

/-- Constructive `Type`-valued derivation for multi-ingredient pot *Bitul b'Shishim*
(SA YD 98–101), carrying exact `Nat` arithmetic witnesses (`permittedVol`, `forbiddenVol`,
`60 * forbiddenVol`, and `permittedVol ≥ 60 * forbiddenVol` or `permittedVol < 60 * forbiddenVol`).
Checks `< 60×` first (all forbidden items fail to nullify), and when `≥ 60×` attributes any
non-nullifiable lock strictly to its locked subset (`lockedItems`). -/
inductive PotBitulDeriv
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    ScopedVerdict → Type where
  | no_forbidden
      (h_empty : (Siman98.positiveForbiddenItems pot).isEmpty = true) :
      PotBitulDeriv pot ctx intentional
        (.notApplicable (.custom "Taaruvos") Siman98.anchorYD98_no_issur.toCitation)
  | below_sixty_fold
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_lt : permittedVol < 60 * forbiddenVol) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur forbItems) (strictestForbiddenTier forbItems)
          Siman98.anchorYD98_1_below_60.toCitation)
  | beryah_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_ber : Siman100.hasBeryahLock forbItems = true)
      (h_locked : locked = lockedItems forbItems .beryah) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          Siman100.anchorYD100_1_beryah.toCitation)
  | davar_chashuv_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : Siman100.hasBeryahLock forbItems = false)
      (h_chashuv : Siman101.hasDavarChashuvLock forbItems = true)
      (h_locked : locked = lockedItems forbItems .davarChashuv) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          Siman101.anchorYD101_1_davar_chashuv.toCitation)
  | sole_maamid_lock
      (forbItems locked : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : Siman100.hasBeryahLock forbItems = false)
      (h_no_chashuv : Siman101.hasDavarChashuvLock forbItems = false)
      (h_maamid : Siman99.hasSoleMaamidLock forbItems = true)
      (h_locked : locked = lockedItems forbItems .soleMaamid) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur locked) (strictestForbiddenTier locked)
          Siman99.anchorYD99_maamid_sole.toCitation)
  | ein_mevatlin_lchatchila
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : Siman100.hasBeryahLock forbItems = false)
      (h_no_chashuv : Siman101.hasDavarChashuvLock forbItems = false)
      (h_no_maamid : Siman99.hasSoleMaamidLock forbItems = false)
      (h_ein : Siman99.isEinMevatlinTriggered intentional ctx = true) :
      PotBitulDeriv pot ctx intentional
        (.applies (primaryForbiddenIssur forbItems) .derabanan
          Siman99.anchorYD99_5_ein_mevatlin.toCitation)
  | bitul_bshishim_ok
      (forbItems : List PotIngredient)
      (h_forb : forbItems = Siman98.positiveForbiddenItems pot)
      (h_ne : forbItems.isEmpty = false)
      (permittedVol forbiddenVol : Nat)
      (h_perm : permittedVol = totalPermittedVol pot)
      (h_fvol : forbiddenVol = totalForbiddenVol pot)
      (h_ge : permittedVol ≥ 60 * forbiddenVol)
      (h_no_ber : Siman100.hasBeryahLock forbItems = false)
      (h_no_chashuv : Siman101.hasDavarChashuvLock forbItems = false)
      (h_no_maamid : Siman99.hasSoleMaamidLock forbItems = false)
      (h_no_ein : Siman99.isEinMevatlinTriggered intentional ctx = false) :
      PotBitulDeriv pot ctx intentional
        (.notApplicable (primaryForbiddenIssur forbItems)
          Siman98.anchorYD98_1_bitul_ok.toCitation)

def PotBitulDeriv.findings
    {pot : List PotIngredient} {ctx : RulingContext} {intentional : Bool} {v : ScopedVerdict} :
    PotBitulDeriv pot ctx intentional v → List IssurFinding
  | .no_forbidden _ => []
  | .below_sixty_fold forbItems _ _ _ _ _ _ _ =>
    findingsForPotItems forbItems Siman98.anchorYD98_1_below_60
  | .beryah_lock _ locked _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked Siman100.anchorYD100_1_beryah
  | .davar_chashuv_lock _ locked _ _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked Siman101.anchorYD101_1_davar_chashuv
  | .sole_maamid_lock _ locked _ _ _ _ _ _ _ _ _ _ _ =>
    findingsForPotItems locked Siman99.anchorYD99_maamid_sole
  | .ein_mevatlin_lchatchila forbItems _ _ _ _ _ _ _ _ _ _ _ =>
    [⟨primaryForbiddenIssur forbItems, .derabanan, Siman99.anchorYD99_5_ein_mevatlin⟩]
  | .bitul_bshishim_ok _ _ _ _ _ _ _ _ _ _ _ _ => []

def PotBitulDeriv.toDerivationNode
    {pot : List PotIngredient} {ctx : RulingContext} {intentional : Bool} {v : ScopedVerdict} :
    PotBitulDeriv pot ctx intentional v → DerivationNode
  | .no_forbidden _ =>
    .node "Taaruvos.pot.no_forbidden"
      "No positive-volume forbidden ingredients in pot -> Not Applicable"
      Siman98.anchorYD98_no_issur
      [("permittedVol", toString (totalPermittedVol pot)), ("forbiddenVol", "0")] [] []
  | .below_sixty_fold forbItems _ _ permV forbV _ _ _ =>
    let iss := primaryForbiddenIssur forbItems
    let sev := issurSeverityForPot iss (strictestForbiddenTier forbItems)
    .node "Taaruvos.pot.below_sixty_fold"
      s!"Insufficient 60x volume for Bitul b'Shishim -> ASSUR ({sev.pretty})"
      Siman98.anchorYD98_1_below_60
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} < {60 * forbV}")] [] []
  | .beryah_lock _ locked _ _ permV forbV _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.beryah_lock"
      s!"Whole forbidden creature (Beryah) is never nullified -> ASSUR ({sev.pretty})"
      Siman100.anchorYD100_1_beryah
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Beryah (YD 100:1)")] [] []
  | .davar_chashuv_lock _ locked _ _ permV forbV _ _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.davar_chashuv_lock"
      s!"Dignified forbidden piece (Davar Chashuv) is not nullified -> ASSUR ({sev.pretty})"
      Siman101.anchorYD101_1_davar_chashuv
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Davar Chashuv (YD 101:1)")] [] []
  | .sole_maamid_lock _ locked _ _ permV forbV _ _ _ _ _ _ _ =>
    let iss := primaryForbiddenIssur locked
    let sev := issurSeverityForPot iss (strictestForbiddenTier locked)
    .node "Taaruvos.pot.sole_maamid_lock"
      s!"Intrinsically forbidden sole Ma'amid is never nullified -> ASSUR ({sev.pretty})"
      Siman99.anchorYD99_maamid_sole
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("lock", "Davar HaMa'amid (YD 87:11 / 99)")] [] []
  | .ein_mevatlin_lchatchila _ _ _ permV forbV _ _ _ _ _ _ _ =>
    .node "Taaruvos.pot.ein_mevatlin_lchatchila"
      "60x volume exists, but Ein Mevatlin Issur L'Chatchila forbids relying on bitul -> ASSUR (D'Rabbanan)"
      Siman99.anchorYD99_5_ein_mevatlin
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} >= {60 * forbV}"),
       ("intentionalNullification", toString intentional),
       ("context", ctx.pretty)] [] []
  | .bitul_bshishim_ok _ _ _ permV forbV _ _ _ _ _ _ _ =>
    .node "Taaruvos.pot.bitul_bshishim_ok"
      "Nullified in 60x b'dieved (Bitul b'Shishim) with no non-nullifiable lock -> Not Applicable"
      Siman98.anchorYD98_1_bitul_ok
      [("permittedVol", toString permV),
       ("forbiddenVol", toString forbV),
       ("threshold_60x", s!"60 * {forbV} = {60 * forbV}"),
       ("witness", s!"{permV} >= {60 * forbV}")] [] []

/-- Exhaustive constructive deriver for multi-ingredient pot *Bitul b'Shishim* (SA YD 98–101). -/
def derivePotBitul
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    Σ v : ScopedVerdict, PotBitulDeriv pot ctx intentional v :=
  let forbItems := Siman98.positiveForbiddenItems pot
  if h_empty : forbItems.isEmpty = true then
    ⟨_, .no_forbidden h_empty⟩
  else
    have h_ne : forbItems.isEmpty = false := Bool.eq_false_iff.mpr h_empty
    let permV := totalPermittedVol pot
    let forbV := totalForbiddenVol pot
    if h_ge : permV ≥ 60 * forbV then
      if h_ber : Siman100.hasBeryahLock forbItems = true then
        ⟨_, .beryah_lock forbItems (lockedItems forbItems .beryah) rfl h_ne
              permV forbV rfl rfl h_ge h_ber rfl⟩
      else
        have h_no_ber : Siman100.hasBeryahLock forbItems = false := Bool.eq_false_iff.mpr h_ber
        if h_chashuv : Siman101.hasDavarChashuvLock forbItems = true then
          ⟨_, .davar_chashuv_lock forbItems (lockedItems forbItems .davarChashuv) rfl h_ne
                permV forbV rfl rfl h_ge h_no_ber h_chashuv rfl⟩
        else
          have h_no_chashuv : Siman101.hasDavarChashuvLock forbItems = false :=
            Bool.eq_false_iff.mpr h_chashuv
          if h_maamid : Siman99.hasSoleMaamidLock forbItems = true then
            ⟨_, .sole_maamid_lock forbItems (lockedItems forbItems .soleMaamid) rfl h_ne
                  permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_maamid rfl⟩
          else
            have h_no_maamid : Siman99.hasSoleMaamidLock forbItems = false :=
              Bool.eq_false_iff.mpr h_maamid
            if h_ein : Siman99.isEinMevatlinTriggered intentional ctx = true then
              ⟨_, .ein_mevatlin_lchatchila forbItems rfl h_ne
                    permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_no_maamid h_ein⟩
            else
              have h_no_ein : Siman99.isEinMevatlinTriggered intentional ctx = false :=
                Bool.eq_false_iff.mpr h_ein
              ⟨_, .bitul_bshishim_ok forbItems rfl h_ne
                    permV forbV rfl rfl h_ge h_no_ber h_no_chashuv h_no_maamid h_no_ein⟩
    else
      have h_lt : permV < 60 * forbV := Nat.lt_of_not_ge h_ge
      ⟨_, .below_sixty_fold forbItems rfl h_ne permV forbV rfl rfl h_lt⟩

/-- Package a `PotBitulDeriv` into a proof-carrying `CertifiedStep`. -/
def derivePotBitulStep
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) : CertifiedStep :=
  let d := derivePotBitul pot ctx intentional
  { verdict := d.1, findings := d.2.findings, derivation := d.2.toDerivationNode }

/-- **4-Part `PsakReceipt` Entrypoint (Multi-Ingredient Pot *Bitul b'Shishim*, SA YD 98–101).** -/
def evalPotBitulReceipt
    (title : String) (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    PsakReceipt :=
  composeCompoundReceipt
    title
    (potToScenarioFacts pot ctx intentional)
    [.leaf (derivePotBitulStep pot ctx intentional)]
    potBitulCheckedDomains
    potBitulUncheckedDomains
    potBitulAssumedMetzius

/-! ## 4. Multi-Ingredient Pot *Bitul*, *Kares* & Lock-Attribution Theorems (SA YD 98–101) -/

/-- **Pot Bitul Monotonicity Theorem:** Adding any permitted ingredient to a pot
that already has 60× volume ALWAYS preserves 60× nullification! -/
theorem pot_bitul_monotone_in_permitted
    (x : PotIngredient) (xs : List PotIngredient)
    (h_perm : x.isForbidden = false)
    (h_60 : hasSixtyFold (totalPermittedVol xs) (totalForbiddenVol xs) = true) :
    hasSixtyFold (totalPermittedVol (x :: xs)) (totalForbiddenVol (x :: xs)) = true :=
  Siman98.pot_bitul_monotone_in_permitted x xs h_perm h_60

private theorem tier_le_strictest
    (x : PotIngredient) (xs : List PotIngredient) (iss : IssurId) (tier : NormTier)
    (hmem : x ∈ xs) (hforb : x.status = .forbidden iss tier) :
    (Ruling.assur tier).severity ≤ (Ruling.assur (strictestForbiddenTier xs)).severity := by
  cases tier with
  | derabanan =>
    cases strictestForbiddenTier xs <;> simp [Ruling.severity]
  | doraisa =>
    have h_st : strictestForbiddenTier xs = .doraisa := by
      unfold strictestForbiddenTier
      split
      · rfl
      · next h =>
        exfalso
        apply h
        rw [List.any_eq_true]
        exact ⟨x, hmem, by simp [hforb]⟩
    rw [h_st]
    exact Nat.le_refl _

/-- **Beryah Invariant Theorem (SA YD 100:1):** If a pot contains ANY whole
forbidden *Beryah* (`vol > 0`), `evalCookedPotBitul` ALWAYS forbids the pot at a
tier at least as strict as the *Beryah*'s own tier — no matter how many permitted
ingredients or how large their volumes are! -/
theorem beryah_never_nullified_at_any_volume
    (b : PotIngredient) (others : List PotIngredient)
    (iss : IssurId) (tier : NormTier) (intent : Bool) (ctx : RulingContext)
    (h_forb : b.status = .forbidden iss tier)
    (h_pos : 0 < b.volume)
    (h_beryah : b.isBeryah = true) :
    ∃ t, (evalCookedPotBitul ⟨b :: others, intent, ctx⟩).floorRuling = .assur t ∧
      (Ruling.assur tier).severity ≤ (Ruling.assur t).severity := by
  have hb_forb : b.isForbidden = true := by
    rcases b with ⟨n, st, v, ber, ch, ma⟩
    simp only at h_forb
    subst h_forb
    rfl
  have hb_keep : (b.isForbidden && decide (b.volume > 0)) = true := by
    simp [hb_forb, h_pos]
  have hforb_cons : Siman98.positiveForbiddenItems (b :: others) =
      b :: Siman98.positiveForbiddenItems others := by
    unfold Siman98.positiveForbiddenItems
    simp [hb_keep]
  unfold evalCookedPotBitul evalCookedPotBitulOutcome Siman98.evalBitulRatioOutcome
  dsimp only
  rw [hforb_cons]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  cases h60 : Siman98.meetsSixtyFold (totalPermittedVol (b :: others)) (totalForbiddenVol (b :: others)) with
  | false =>
    refine ⟨strictestForbiddenTier (b :: Siman98.positiveForbiddenItems others),
            ?_, tier_le_strictest b _ iss tier (List.mem_cons_self ..) h_forb⟩
    simp [ScopedVerdict.floorRuling]
  | true =>
    have hber_lock : Siman100.hasBeryahLock (b :: Siman98.positiveForbiddenItems others) = true :=
      Siman100.hasBeryahLock_cons_true b _ h_beryah
    have hlock : detectLock (b :: Siman98.positiveForbiddenItems others) = some .beryah := by
      unfold detectLock
      simp [hber_lock]
    have hb_mem_locked : b ∈ lockedItems (b :: Siman98.positiveForbiddenItems others) .beryah := by
      unfold lockedItems
      exact Siman100.mem_beryahLockedItems_of_mem (List.mem_cons_self ..) h_beryah
    refine ⟨strictestForbiddenTier (lockedItems (b :: Siman98.positiveForbiddenItems others) .beryah),
            ?_, tier_le_strictest b _ iss tier hb_mem_locked h_forb⟩
    simp [hlock, evalLockVerdict, Siman100.Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]

/-- **Systemic No-Downgrade Invariant (*Ein Mevatlin*):**
Setting `intentionalNullification := true` can NEVER weaken a pot's ruling
severity (e.g., it can NEVER downgrade a `< 60×` *D'Oraisa* mixture to *D'Rabbanan*). -/
theorem intentional_nullification_never_weakens_pot_ruling (pot : CookedPot) :
    (evalCookedPotBitul { pot with intentionalNullification := false }).floorRuling.severity ≤
    (evalCookedPotBitul { pot with intentionalNullification := true }).floorRuling.severity := by
  rcases pot with ⟨ings, intent, ctx⟩
  unfold evalCookedPotBitul evalCookedPotBitulOutcome Siman98.evalBitulRatioOutcome
  dsimp only
  by_cases h_emp : (Siman98.positiveForbiddenItems ings).isEmpty = true
  · simp [h_emp]
  · simp only [h_emp]
    cases h60 : Siman98.meetsSixtyFold (totalPermittedVol ings) (totalForbiddenVol ings) with
    | false =>
      simp [ScopedVerdict.floorRuling, Ruling.severity]
    | true =>
      simp only [↓reduceIte]
      cases hlock : detectLock (Siman98.positiveForbiddenItems ings) with
      | some lock =>
        cases lock <;> exact Nat.le_refl _
      | none =>
        unfold Siman99.evalEinMevatlinOutcome Siman99.isEinMevatlinTriggered
        cases ctx <;> simp [ScopedVerdict.floorRuling, Ruling.severity]

/-- **Strong Soundness Theorem (`PotBitulDeriv`):**
`derivePotBitul` produces the EXACT same `floorRuling` as `evalPotBitul` across ALL pots,
contexts, and `intentional` flags! -/
theorem derivePotBitul_eq_eval
    (pot : List PotIngredient) (ctx : RulingContext) (intentional : Bool) :
    (derivePotBitul pot ctx intentional).1.floorRuling =
      (evalPotBitul pot ctx intentional).floorRuling := by
  unfold derivePotBitul evalPotBitul evalCookedPotBitul evalCookedPotBitulOutcome
    Siman98.evalBitulRatioOutcome
  dsimp only
  by_cases h_empty : (Siman98.positiveForbiddenItems pot).isEmpty = true
  · simp [h_empty, ScopedVerdict.floorRuling]
  · simp only [h_empty, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    by_cases h_ge : totalPermittedVol pot ≥ 60 * totalForbiddenVol pot
    · have h60 : Siman98.meetsSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) = true :=
        (Siman98.hasSixtyFold_iff_ge _ _).mpr h_ge
      simp only [h_ge, ↓reduceDIte, h60, ↓reduceIte]
      unfold detectLock
      by_cases h_ber : Siman100.hasBeryahLock (Siman98.positiveForbiddenItems pot) = true
      · simp [h_ber, evalLockVerdict, Siman100.Seif01.evalBeryahLockVerdict, ScopedVerdict.floorRuling]
      · simp only [h_ber, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        by_cases h_ch : Siman101.hasDavarChashuvLock (Siman98.positiveForbiddenItems pot) = true
        · simp [h_ch, evalLockVerdict, Siman101.Seif01.evalDavarChashuvLockVerdict, ScopedVerdict.floorRuling]
        · simp only [h_ch, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          by_cases h_ma : Siman99.hasSoleMaamidLock (Siman98.positiveForbiddenItems pot) = true
          · simp [h_ma, evalLockVerdict, Siman99.Seif05.evalSoleMaamidLockVerdict, ScopedVerdict.floorRuling]
          · simp only [h_ma, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
            unfold Siman99.evalEinMevatlinOutcome
            by_cases h_ein : Siman99.isEinMevatlinTriggered intentional ctx = true
            · simp [h_ein, ScopedVerdict.floorRuling]
            · simp [h_ein, ScopedVerdict.floorRuling]
    · have h60 : Siman98.meetsSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) = false := by
        unfold Siman98.meetsSixtyFold
        cases h : hasSixtyFold (totalPermittedVol pot) (totalForbiddenVol pot) with
        | false => rfl
        | true => exact False.elim (h_ge ((Siman98.hasSixtyFold_iff_ge _ _).mp h))
      simp [h_ge, h60, ScopedVerdict.floorRuling]

/-- **H1 Regression 1 (Pork before Blood Preserves *Kares* & All Active *Shemos Issur*):**
In `[broth 50, pork 1, blood 1]` (`50 < 120`), list order NEVER drops *Dam* (*Kares*):
the receipt emits `.assurFloor (.doraisa .kares)` AND preserves findings for BOTH
`.maachalosAsuros` and `.dam`! -/
theorem pot_bitul_pork_before_blood_preserves_kares :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 50, false, false, false⟩,
        ⟨"pork",  .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩ ]
    let r := evalPotBitulReceipt "H1a: Pork + Blood (<60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor (.doraisa .kares)] ∧
    .dam ∈ issurs ∧
    .maachalosAsuros ∈ issurs := by
  decide

/-- **H1 Regression 2 (Rabbinic *Beryah* Does NOT Escalate Nullified Blood):**
In `[broth 1000, blood 1, rabbinic_beryah 1]` (`1000 ≥ 120`), blood is nullified in 60×
while only the Rabbinic *Beryah* remains locked: the receipt emits `.assurFloor .derabanan`
(NOT `D'Oraisa — Kares`) with finding strictly for `.maachalosAsuros` (NOT `.dam`)! -/
theorem pot_bitul_rabbinic_beryah_does_not_escalate_nullified_blood :
    let pot : List PotIngredient :=
      [ ⟨"broth", .permitted, 1000, false, false, false⟩,
        ⟨"blood", .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"rabbinic_beryah", .forbidden .maachalosAsuros .derabanan, 1, true, false, false⟩ ]
    let r := evalPotBitulReceipt "H1b: Nullified Blood + Rabbinic Beryah (>=60x)" pot .bdieved false
    let issurs := r.positions.flatMap (fun p => p.activeFindings.map (fun f => f.issur))
    (r.positions.map (·.status)) = [.assurFloor .derabanan] ∧
    issurs = [.maachalosAsuros] := by
  decide

end HalachaLib.Pipelines.PotBitul
