import HalachaLib

/-!
# `Tests.ExhaustiveHarness` — Exhaustive Combinatorial & Primary-Source Golden Verifier

Automatically sweeps finite input grids across ALL modules (`Siman87` + `BasicKashrus`,
`Taaruvos` YD 92 & 98–101, and `NatBarNat` YD 95–96 & 103) and asserts:
1. **Zero empty citations** across every single position of every single input combination.
2. **Zero citation/wording bugs** (no `"beef"`/`"kosher livestock"` for poultry/game,
   no `"SA 87:10"`, no `"SA YD 87:3"` for *chalav chayah*, no `"Ramban/Rashba"` for
   human flesh *D'Rabbanan*).
3. **Exact `DisputeTree` ↔ typeclass equivalence** over all 32 `Shita87` and 4 `ShitaNatBarNat`
   configurations.
4. **All 14 external-audit golden regression checks** grounded directly in the verbatim
   *Shulchan Aruch*, *Rema*, and *Shach* texts.

Exits with non-zero status code on ANY failure so CI fails fast on any regression.
-/

open HalachaLib
open HalachaLib.Issurim
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Taaruvos
open HalachaLib.YorehDeah.NatBarNat

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private structure HarnessState where
  checks : Nat := 0
  failures : Array String := #[]

private abbrev HarnessM := StateT HarnessState IO

private def assertTrue (label : String) (cond : Bool) : HarnessM Unit := do
  modify fun st =>
    if cond then
      { st with checks := st.checks + 1 }
    else
      { st with checks := st.checks + 1, failures := st.failures.push label }

private def allShitas87 : List Shita87 :=
  let bools := [false, true]
  bools.flatMap fun ma =>
  bools.flatMap fun tm =>
  bools.flatMap fun mm =>
  bools.flatMap fun rw =>
  bools.map fun lsm =>
    { marisOnDerabanan := ⟨ma⟩
      marisOnTemeah    := ⟨tm⟩
      maleMilk         := ⟨mm⟩
      rawWhey          := ⟨rw⟩
      stomachMilk      := ⟨lsm⟩ }

private def allShitasNat : List ShitaNatBarNat :=
  [false, true].flatMap fun n =>
  [false, true].map fun c =>
    { natBarNatLchatchila := ⟨n⟩, charifEinoBenYomo := ⟨c⟩ }

private def allMeatPortions : List MeatPortion :=
  [ .behemahTehorah .shor .flesh,
    .behemahTehorah .seh .flesh,
    .behemahTehorah .ez .flesh,
    .behemahTehorah .shor .shalilFetus,
    .behemahTehorah .shor .nonFleshStructural,
    .behemahTehorah .shor .blood,
    .behemahTemeah .flesh,
    .behemahTemeah .shalilFetus,
    .behemahTemeah .nonFleshStructural,
    .behemahTemeah .blood,
    .chayahTehorah .flesh,
    .chayahTehorah .shalilFetus,
    .chayahTehorah .nonFleshStructural,
    .chayahTehorah .blood,
    .ofTahor .flesh,
    .ofTahor .blood,
    .ofTahor .eggFinished,
    .ofTahor .eggUnfinishedYolkOnly,
    .dagTahor .flesh,
    .dagTahor .blood,
    .chagavTahor .flesh,
    .chagavTahor .blood,
    .human .flesh,
    .human .blood ]

private def allMilkSubstances : List MilkSubstance :=
  [ .liveAnimalMilk (.behemahTehorah .shor) false,
    .liveAnimalMilk (.behemahTehorah .shor) true,
    .liveAnimalMilk .behemahTemeah false,
    .liveAnimalMilk .behemahTemeah true,
    .liveAnimalMilk .chayahTehorah false,
    .liveAnimalMilk .chayahTehorah true,
    .liveAnimalMilk .human false,
    .liveAnimalMilk .human true,
    .deadAnimalMilk (.behemahTehorah .shor),
    .deadAnimalMilk .behemahTemeah,
    .deadAnimalMilk .chayahTehorah,
    .maleAnimalMilk (.behemahTehorah .shor),
    .maleAnimalMilk .behemahTemeah,
    .maleAnimalMilk .chayahTehorah,
    .rawWheyNesiuvai,
    .boiledClearWheyWater,
    .stomachMilkTzalul,
    .stomachMilkKarush,
    .pareveSubstitute ]

private def allMixtureActions : List MixtureAction :=
  [ .cook .fire,
    .cook .smoked,
    .cook .hotSprings,
    .eat (.cooked .fire),
    .eat (.cooked .smoked),
    .eat .cold,
    .benefit (.cooked .fire),
    .benefit .cold ]

private def isKosherLivestockMeat : MeatPortion → Bool
  | .behemahTehorah _ _ => true
  | _ => false

/-- Part 1: Exhaustive sweep over all 14,592 Siman 87 + BasicKashrus scenarios
(24 `MeatPortion` × 19 `MilkSubstance` × 2 `hasHeker` × 2 `ctx` × 8 `MixtureAction`). -/
private def runSiman87Sweep : HarnessM Nat := do
  let mut count : Nat := 0
  let shitas := allShitas87
  for meat in allMeatPortions do
    for liquid in allMilkSubstances do
      for heker in [false, true] do
        for ctx in [RulingContext.lchatchila, RulingContext.bdieved] do
          for act in allMixtureActions do
            count := count + 1
            let mix : FoodMixture := ⟨meat, liquid, heker, ctx⟩
            let tree := evalFullPsakTree mix act
            let res := tree.toResolution
            -- 1. Non-empty positions & zero empty citations (Audit #9)
            assertTrue s!"Siman87 empty positions on {repr mix} / {repr act}"
              (!res.positions.isEmpty)
            for pos in res.positions do
              assertTrue s!"Siman87 EMPTY CITATION on {repr mix} / {repr act}"
                (!pos.result.receipts.isEmpty)
              for c in pos.result.receipts do
                -- 2. Citation & wording integrity checks (Audit #11)
                assertTrue s!"Bad citation 'SA 87:10' in {c.source}"
                  (!containsSubstr c.source "SA 87:10")
                assertTrue s!"Bad attribution 'Ramban/Rashba' for human flesh in {c.principle}"
                  (!containsSubstr c.principle "Ramban/Rashba")
                if !isKosherLivestockMeat meat then
                  assertTrue s!"Wording bug: non-livestock meat '{meat.describe}' described as 'kosher livestock' in: {c.principle}"
                    (!containsSubstr c.principle "kosher livestock")
                  assertTrue s!"Wording bug: non-livestock meat '{meat.describe}' described as 'beef' in: {c.principle}"
                    (!containsSubstr c.principle "beef")
                match liquid with
                | .liveAnimalMilk .chayahTehorah _ =>
                  assertTrue s!"Bad citation 'SA YD 87:3' on chayah milk in {c.source}: {c.principle}"
                    (!(containsSubstr c.source "87:3" && containsSubstr c.principle "chayah"))
                | _ => pure ()
            -- 3. Exact agreement across all 32 Shita87 valuations
            if heker == false && ctx == .lchatchila then
              for s in shitas do
                let expected := (evalFullPsakWithShita s mix act).outcomeKey
                let actual := (tree.eval s.toValuation).outcomeKey
                assertTrue s!"Siman87 tree/shita mismatch on {repr mix} / {repr act}"
                  (actual == expected)
  return count

/-- Part 2: Exhaustive sweep over `evalSiman87CheeseRennetBdieved` (YD 87:10–11, Audit #8). -/
private def runRennetSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let rTypes : List CheeseRennet :=
    [ .stomachMilkSaltedCurdledKarush,
      .stomachMilkSaltedLiquidTzalul,
      .kosherStomachSkinOrHaKeivah,
      .forbiddenStomachSkinNeveilah ]
  let epStates : List Epistemic := [.vadaiTrue, .safek, .vadaiFalse]
  for rt in rTypes do
    for mVol in [0, 59, 60, 100] do
      for rVol in [0, 1, 2] do
        for permCoag in [false, true] do
          for ep in epStates do
            count := count + 1
            let v := evalSiman87CheeseRennetBdieved rt mVol rVol permCoag ep
            -- Audit #8: zero forbidden rennet MUST ALWAYS be MUTAR!
            if rVol == 0 then
              assertTrue s!"Rennet vol=0 must be MUTAR, got {repr v.floorRuling} on {repr rt}/{repr ep}"
                (v.floorRuling == .mutar)
            -- Audit #11: Rema 87:10 must NOT say "SA 87:10"
            let cit := match v with
              | .notApplicable _ c => c
              | .applies _ _ c => c
              | .needsPosek _ _ _ c => c
            assertTrue s!"Bad citation 'SA 87:10' in rennet: {cit.source}"
              (!containsSubstr cit.source "SA 87:10")
  return count

/-- Part 3: Exhaustive sweep over `ChananDropScenario` (YD 92:1–4) + `CookedPot` (YD 98–101). -/
private def runTaaruvosSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let kinds : List DropIssurKind := [.milkOnMeat, .otherTorahIssur]
  let stirrings : List StirringState :=
    [.stirredOrCoveredInitially, .stirredLaterOnly, .neverStirredOrCovered]
  for dk in kinds do
    for st in stirrings do
      for davuk in [false, true] do
        for hefsed in [false, true] do
          for dVol in [0, 1, 2] do
            for pVol in [30, 50, 60] do
              for rVol in [0, 59, 60, 120, 1000, 3120] do
                count := count + 1
                let sc : ChananDropScenario :=
                  { dropKind := dk, dropVol := dVol, pieceVol := pVol,
                    restOfPotVol := rVol, stirring := st,
                    isDavukOrFullyOutOfGravy := davuk, hefsedMerubah := hefsed }
                let resRest := evalChananResolution sc
                let resHit := evalChananHitPieceResolution sc
                assertTrue s!"Chanan rest empty positions on {repr sc}" (!resRest.positions.isEmpty)
                assertTrue s!"Chanan hit empty positions on {repr sc}" (!resHit.positions.isEmpty)
                for p in resRest.positions do
                  assertTrue s!"Chanan rest EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
                for p in resHit.positions do
                  assertTrue s!"Chanan hit EMPTY CITATION on {repr sc}" (!p.result.receipts.isEmpty)
  -- Golden YD 92:2 & 92:4 checks (Audit #2)
  let neverStirredMilk : ChananDropScenario :=
    { dropKind := .milkOnMeat, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .neverStirredOrCovered }
  assertTrue "Audit #2a (Rema 92:2): 1mL milk on 30mL piece, 1000mL pot NEVER stirred -> rest MUTAR"
    ((letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot neverStirredMilk).floorRuling == .mutar) &&
     (evalChananResolution neverStirredMilk).isKuliAlma)
  assertTrue "Audit #2a (Rema 92:2): hit piece in never-stirred milk drop -> ASSUR D'Oraisa"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece neverStirredMilk).floorRuling == .assur .doraisa)

  let mechaber92_4 : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := true }
  assertTrue "Audit #2b (Mechaber 92:4): with 60x vs drop, hit piece returns to MUTAR (חוזרת להיות מותרת)"
    (letI : ChananOnOtherIssurimRule := ⟨false⟩; (evalChananHitPiece mechaber92_4).floorRuling == .mutar)
  assertTrue "Audit #2b (Rema & Shach 92:4): hit piece remains ASSUR D'Rabbanan under Rema"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananHitPiece mechaber92_4).floorRuling == .assur .derabanan)

  let nonDavukInGravy : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 1, pieceVol := 30, restOfPotVol := 1000,
      stirring := .stirredLaterOnly, isDavukOrFullyOutOfGravy := false }
  assertTrue "Audit #2c (Rema 92:4): non-davuk & partly in gravy -> NO Chanan on rest of pot (MUTAR)"
    (letI : ChananOnOtherIssurimRule := ⟨true⟩; (evalChananRestOfPot nonDavukInGravy).floorRuling == .mutar)

  -- Golden YD 98–101 checks (Audits #1, #3a, #5)
  let pot98_9 : CookedPot :=
    { ingredients := [
        ⟨"soup",    .permitted, 59, false, false, false⟩,
        ⟨"blood",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"cheilev", .forbidden .maachalosAsuros .doraisa, 1, false, false, false⟩ ] }
  assertTrue "Audit #1a (SA 98:9): 59mL soup + 1mL blood + 1mL cheilev -> MUTAR"
    ((evalCookedPotBitul pot98_9).floorRuling == .mutar)

  let potMixedTierDistinctAssur : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 500, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1b (SA 98:9 tier): 500 soup + 1 D'Oraisa + 10 D'Rabbanan -> ASSUR D'Rabbanan (not D'Oraisa!)"
    ((evalCookedPotBitul potMixedTierDistinctAssur).floorRuling == .assur .derabanan)

  let potMixedTierDistinctMutar : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 600, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1b' (SA 98:9): 600 soup + 1 D'Oraisa + 10 D'Rabbanan -> 601 >= 600 -> MUTAR"
    ((evalCookedPotBitul potMixedTierDistinctMutar).floorRuling == .mutar)

  let potMixedTierSame : CookedPot :=
    { ingredients := [
        ⟨"soup",       .permitted, 500, false, false, false⟩,
        ⟨"damTorah",   .forbidden .dam .doraisa, 1, false, false, false⟩,
        ⟨"damRabanan", .forbidden .dam .derabanan, 10, false, false, false⟩ ] }
  assertTrue "Audit #1c (SA 98:9 same-issur tier): 500 soup + 1 D'Oraisa + 10 D'Rabbanan -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potMixedTierSame).floorRuling == .assur .derabanan)

  let potMixedTierOrderCheck : CookedPot :=
    { ingredients := [
        ⟨"soup",      .permitted, 50, false, false, false⟩,
        ⟨"derabanan", .forbidden .basarBeChalav .derabanan, 10, false, false, false⟩,
        ⟨"blood",     .forbidden .dam .doraisa, 2, false, false, false⟩ ] }
  assertTrue "Audit #1d (SA 98:9 strictest failing tier): failing D'Oraisa wins even when listed after failing D'Rabbanan"
    ((evalCookedPotBitul potMixedTierOrderCheck).floorRuling == .assur .doraisa)

  let potAccidental60 : CookedPot :=
    { ingredients := [⟨"soup", .permitted, 60, false, false, false⟩,
                      ⟨"drop", .forbidden .dam .doraisa, 1, false, false, false⟩],
      queryKind := .eatAccidentalMixture }
  let potDelibLchatchila : CookedPot := { potAccidental60 with queryKind := .deliberateMixLchatchila }
  let potDelibNullifier : CookedPot := { potAccidental60 with queryKind := .eatAfterDeliberateBitul true }
  let potDelibOthers : CookedPot := { potAccidental60 with queryKind := .eatAfterDeliberateBitul false }
  assertTrue "Audit #3a (SA 99:5): accidental 60x -> MUTAR"
    ((evalCookedPotBitul potAccidental60).floorRuling == .mutar)
  assertTrue "Audit #3a (SA 99:5): deliberate l'chatchila -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potDelibLchatchila).floorRuling == .assur .derabanan)
  assertTrue "Audit #3a (SA 99:5): after deliberate bitul for nullifier -> ASSUR D'Rabbanan"
    ((evalCookedPotBitul potDelibNullifier).floorRuling == .assur .derabanan)
  assertTrue "Audit #3a (SA 99:5): after deliberate bitul for others -> MUTAR (ולשאר כל אדם מותר)"
    ((evalCookedPotBitul potDelibOthers).floorRuling == .mutar)

  let potBeryah0 : CookedPot :=
    { ingredients := [
        ⟨"soup", .permitted, 5000, false, false, false⟩,
        ⟨"fly",  .forbidden .maachalosAsuros .doraisa, 0, true, false, false⟩ ] }
  assertTrue "Audit #5 (YD 100:1): Beryah at volume=0 in 5000mL soup -> ASSUR D'Oraisa"
    ((evalCookedPotBitul potBeryah0).floorRuling == .assur .doraisa)

  let potBoundary59 : CookedPot :=
    { ingredients := [⟨"soup", .permitted, 59, false, false, false⟩,
                      ⟨"drop", .forbidden .dam .doraisa, 1, false, false, false⟩] }
  assertTrue "Boundary 59:1 -> ASSUR D'Oraisa"
    ((evalCookedPotBitul potBoundary59).floorRuling == .assur .doraisa)

  return count

/-- Part 4: Exhaustive sweep over `NatBarNat` (YD 95–96, 103) across 3,840 scenarios. -/
private def runNatBarNatSweep : HarnessM Nat := do
  let mut count : Nat := 0
  let flavors : List FlavorKind :=
    [.pareve, .meat, .dairy, .nonKosherIssur .maachalosAsuros]
  let queries : List UtensilQuery :=
    [.cookLchatchilaInPot, .eatAlreadyCookedFood .lchatchila, .eatAlreadyCookedFood .bdieved]
  let shitas := allShitasNat
  for abs in flavors do
    for byo in [false, true] do
      for dirty in [false, true] do
        for isCharif in [false, true] do
          for comp in flavors do
            for q in queries do
              for cooked in [false, true] do
                for fVol in [10, 59, 60, 119, 120] do
                  count := count + 1
                  let pot : Utensil := ⟨abs, byo, dirty⟩
                  let vols : UtensilCookingVols := { foodVol := fVol, residueVol := 1, absorbedPotVol := 1 }
                  let tree := evalEatCookedPareveWithTree pot isCharif comp q cooked vols
                  let res := (combineVerdictTrees [tree]).toResolution
                  assertTrue s!"NatBarNat empty positions on {repr pot}" (!res.positions.isEmpty)
                  for p in res.positions do
                    assertTrue s!"NatBarNat EMPTY CITATION on {repr pot}" (!p.result.receipts.isEmpty)
                  if fVol == 10 || fVol == 60 then
                    for s in shitas do
                      let expected :=
                        letI := s.natBarNatLchatchila
                        letI := s.charifEinoBenYomo
                        (evalEatCookedPareveWith pot isCharif comp q cooked vols).floorRuling
                      let actual := (tree.eval s.toValuation).floorRuling
                      assertTrue s!"NatBarNat tree/shita mismatch on {repr pot}"
                        (actual == expected)
  -- Golden YD 95, 96, 103 checks (Audits #3b, #4, #10)
  let cleanOldTreif : Utensil := ⟨.nonKosherIssur .maachalosAsuros, false, false⟩
  assertTrue "Audit #3b (SA 103:5): already-cooked food in clean Eino Ben Yomo treif pot -> MUTAR even w/ lchatchila eat ctx"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanOldTreif false .pareve (.eatAlreadyCookedFood .lchatchila)).floorRuling == .mutar)
  assertTrue "Audit #3b (SA 103:5): cooking l'chatchila in clean Eino Ben Yomo treif pot -> ASSUR D'Rabbanan"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanOldTreif false .pareve .cookLchatchilaInPot).floorRuling == .assur .derabanan)

  let dirtyDairy : Utensil := ⟨.dairy, true, true⟩
  assertTrue "Audit #4a (SA 95:1): dirty dairy pot w/ 59x -> ASSUR; w/ 60x -> MUTAR b'dieved"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith dirtyDairy false .meat (.eatAlreadyCookedFood .bdieved) false ⟨59, 1, 1⟩).floorRuling == .assur .derabanan &&
     (evalEatCookedPareveWith dirtyDairy false .meat (.eatAlreadyCookedFood .bdieved) false ⟨60, 1, 1⟩).floorRuling == .mutar)

  let cleanDairy : Utensil := ⟨.dairy, true, false⟩
  assertTrue "Audit #4b (Rema 95:2 / SA 96:1): charif in Ben Yomo dairy pot w/ 59x -> ASSUR; w/ 60x -> MUTAR b'dieved"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith cleanDairy true .meat (.eatAlreadyCookedFood .bdieved) true ⟨59, 1, 1⟩).floorRuling == .assur .doraisa &&
     (evalEatCookedPareveWith cleanDairy true .meat (.eatAlreadyCookedFood .bdieved) true ⟨60, 1, 1⟩).floorRuling == .mutar)

  let dirtyOldTreif : Utensil := ⟨.nonKosherIssur .maachalosAsuros, false, true⟩
  assertTrue "Audit #4c (Rema 103:5): dirty Eino Ben Yomo treif pot w/ 59x -> ASSUR D'Oraisa; w/ 60x -> MUTAR"
    (letI : NatBarNatLchatchilaRule := ⟨false⟩; letI : CharifRejuvenatesEinoBenYomoRule := ⟨true⟩
     (evalEatCookedPareveWith dirtyOldTreif false .pareve (.eatAlreadyCookedFood .bdieved) false ⟨59, 1, 1⟩).floorRuling == .assur .doraisa &&
     (evalEatCookedPareveWith dirtyOldTreif false .pareve (.eatAlreadyCookedFood .bdieved) false ⟨60, 1, 1⟩).floorRuling == .mutar)

  assertTrue "Audit #10 (Mechaber SA 103:6): Mechaber is listed on stringent (trueAnchors) side, NOT lenient side"
    (disputeCharifEinoBenYomo.trueAnchors.any (fun a => containsSubstr a "Mechaber") &&
     !(disputeCharifEinoBenYomo.falseAnchors.any (fun a => containsSubstr a "Mechaber")))

  return count

/-- Part 5: Remaining Primary-Source Golden Checks (Audits #6, #7, #10 Shach, #11). -/
private def runGoldenSourceChecks : HarnessM Unit := do
  -- Audit #6: Human blood in kosher milk mixture vs standalone (SA & Rema YD 66:10)
  let humanBloodInMilk : FoodMixture :=
    ⟨.human .blood, .liveAnimalMilk (.behemahTehorah .shor) false, false, .bdieved⟩
  assertTrue "Audit #6 (Rema 66:10): human blood in kosher milk mixture -> MUTAR L'Kuli Alma"
    (let res := evalResolution humanBloodInMilk (.eat (.cooked .fire))
     res.isKuliAlma && res.positions.all (fun p => p.result.ruling == .mutar))
  assertTrue "Audit #6 (SA 66:10): standalone human blood -> ASSUR D'Rabbanan (Mar'is Ayin)"
    ((seif_66_10_humanBlood false).floorRuling == .assur .derabanan)

  -- Audit #7: Cold beef + almond milk without almonds (Shach YD 87:6)
  let coldBeefAlmond : FoodMixture :=
    ⟨.behemahTehorah .shor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let remaCold := evalFullPsakWithShita ShitaRema.bundle coldBeefAlmond (.eat .cold)
  let shachCold := evalFullPsakWithShita ShitaShach.bundle coldBeefAlmond (.eat .cold)
  assertTrue "Audit #7 (Shach 87:6): cold beef + almond milk -> MUTAR under Rema (almonds only needed when cooked)"
    (remaCold.ruling == .mutar)
  assertTrue "Audit #7 (Shach 87:6): cold beef + almond milk -> ASSUR D'Rabbanan under Shach"
    (shachCold.ruling == .assur .derabanan)

  -- Audit #10: Shach holds chicken cooked in almond milk requires almonds (YD 87 s.k. 6)
  let cookedChickenAlmond : FoodMixture :=
    ⟨.ofTahor .flesh, .pareveSubstitute, false, .lchatchila⟩
  let shachChicken := evalFullPsakWithShita ShitaShach.bundle cookedChickenAlmond (.eat (.cooked .fire))
  assertTrue "Audit #10 (Shach 87 s.k. 6): Shach forbids chicken cooked in almond milk without almonds"
    (shachChicken.ruling == .assur .derabanan)
  assertTrue "Audit #10 (Shach 87 s.k. 6): Shach listed in trueAnchors of disputeMarisAyinOnDerabanan"
    (disputeMarisAyinOnDerabanan.trueAnchors.any (fun a => containsSubstr a "Shach") &&
     !(disputeMarisAyinOnDerabanan.falseAnchors.any (fun a => containsSubstr a "Shach")))

  -- Audit #11: Rema 87:10 citation check (NOT "SA 87:10")
  let vRema87_10 := seif_87_10_saltedStomachMilkRennet false 10 1
  assertTrue "Audit #11 (Rema 87:10): salted curdled stomach milk cites Rema YD 87:10"
    (match vRema87_10 with
     | .notApplicable _ c => containsSubstr c.source "Rema YD 87:10"
     | _ => false)

  -- Audit #11: Human flesh cites Tosafos/Rosh (Rema 79:1), NOT Ramban/Rashba
  let humanFleshV := seif_79_1_nonKosherAndHumanFlesh (.human .flesh)
  assertTrue "Audit #11 (Rema 79:1): human flesh cites Tosafos/Rosh"
    (match humanFleshV with
     | .applies _ _ c => containsSubstr c.principle "Tosafos" && containsSubstr c.principle "Rosh"
     | _ => false)

def main : IO Unit := do
  let ((n87, nRen, nTaar, nNat), st) ← (do
    let n87 ← runSiman87Sweep
    let nRen ← runRennetSweep
    let nTaar ← runTaaruvosSweep
    let nNat ← runNatBarNatSweep
    runGoldenSourceChecks
    return (n87, nRen, nTaar, nNat)).run {}
  if st.failures.isEmpty then
    IO.println s!"EXHAUSTIVE HARNESS PASSED: {st.checks} assertions verified clean across:"
    IO.println s!"  - Siman 87 + BasicKashrus: {n87} scenarios (0 empty citations, 0 wording bugs, 32-shita tree equivalence)"
    IO.println s!"  - Rennet (YD 87:10-11):    {nRen} scenarios (vol=0 always MUTAR, Rema 87:10 citation)"
    IO.println s!"  - Ta'aruvos & Chanan:      {nTaar} scenarios (YD 92:1-4, 98:1/9, 99:5, 100:1, 101:1)"
    IO.println s!"  - Nat bar Nat & Charif:    {nNat} scenarios (YD 95:1-2, 96:1, 103:5-6 + 60x boundaries)"
    IO.println s!"  - All 14 primary-source audit regressions verified!"
  else
    IO.eprintln s!"EXHAUSTIVE HARNESS FAILED: {st.failures.size} failure(s) out of {st.checks} assertions:"
    for msg in st.failures.extract 0 25 do
      IO.eprintln s!"  FAIL: {msg}"
    IO.Process.exit 1
