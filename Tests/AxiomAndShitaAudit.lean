import Lean
import HalachaLib

/-!
# `Tests.AxiomAndShitaAudit` — Compile-Time Axiom Audit & Multi-Siman Scenario Runner

1. **Compile-time Axiom Audit** (`Lean.collectAxioms`):
   Verifies every key theorem across `Core`, `Siman87`, `Taaruvos` (YD 92, 98–101),
   and `NatBarNat` (YD 95–96, 103) depends ONLY on standard Lean kernel axioms.
2. **Uniform Dispute-Driven CLI (`main`)**:
   Demonstrates Siman 87, *Chanan* (YD 92:1–4), Multi-Ingredient *Ta'aruvos*
   (YD 98–101), and *Nat bar Nat* + *Davar Charif* (YD 95–96, 103) through one
   uniform `HalachicResolution` renderer.
-/

open Lean
open HalachaLib
open HalachaLib.Issurim
open HalachaLib.YorehDeah.Siman87
open HalachaLib.YorehDeah.Taaruvos
open HalachaLib.YorehDeah.NatBarNat

def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

#eval show MetaM Unit from do
  let targets : List Name := [
    -- Core lattice, composition & dispute-driven resolution
    ``Ruling.combine_comm,
    ``Ruling.combine_assoc,
    ``Ruling.combine_never_weakens_left,
    ``combineVerdicts_preserves_doraisa,
    ``buildDisputeResolution_nonempty,
    ``buildDisputeResolution_kuliAlma_iff_no_sensitive,
    ``buildDisputeResolution_kuliAlma_singleton,
    ``efshar_levarer_blocks_sfek_sfeika,
    ``shem_echad_blocks_sfek_sfeika,
    ``satrei_ahadei_blocks_sfek_sfeika,
    ``sfek_sfeika_rov_vs_shem_echad,
    ``adding_permitted_preserves_sixty_fold,
    ``sole_assur_maamid_never_nullified,
    ``zeh_vezeh_gorem_restores_bitul,
    -- Siman 87 (Basar B'Chalav)
    ``evalBasarBeChalav_iff_prohibits,
    ``evalResolution_kuliAlma_universal,
    ``pork_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar,
    ``blood_cooked_in_milk_eat_always_doraisa_and_hanaah_mutar,
    ``rema_87_1_non_doraisa_permitted_in_hanaah,
    ``seif_87_2_invariance,
    ``seif_87_3_vs_rema_87_4_spectrum,
    ``seif_87_3_and_4_maris_ayin_fixes,
    ``seif_87_5_poultry_eggs_consistent,
    ``seif_87_6_male_milk_machlokes,
    ``seif_87_9_stomach_milk_split,
    ``seif_87_11_neveilah_maamid_1000x_still_assur,
    ``seif_87_11_zeh_vezeh_gorem_60x_permits,
    ``seif_87_11_uncertain_sufficiency_with_60x_triggers_posek_boundary,
    ``seif_87_11_uncertain_sufficiency_below_60x_is_formally_doraisa,
    -- Siman 92, 98–101 (Ta'aruvos, Bitul b'Shishim & Chanan)
    ``pot_bitul_monotone_in_permitted,
    ``beryah_never_nullified_at_any_volume,
    ``chanan_amplifies_required_volume,
    ``chanan_divergence_window,
    ``stirring_saves_pot_from_chanan,
    ``milk_drop_chanan_is_kuli_alma,
    -- Siman 95–96, 103 (Nat bar Nat & Davar Charif)
    ``nat_bar_nat_dissura_always_assur_kuli_alma,
    ``charif_in_ben_yomo_breaks_nat_bar_nat_kuli_alma,
    ``nat_bar_nat_dheteira_bdieved_kuli_alma_mutar,
    ``nat_bar_nat_lchatchila_exact_split,
    ``clean_eino_ben_yomo_non_charif_bdieved_kuli_alma_mutar,
    ``charif_eino_ben_yomo_exact_split
  ]
  for nm in targets do
    let axioms ← collectAxioms nm
    for ax in axioms do
      if !(ax ∈ allowedAxioms) then
        throwError "AUDIT FAILED: theorem {nm} depends on disallowed axiom {ax}"
  IO.println s!"AXIOM AUDIT PASSED: {targets.length} theorems verified clean (0 sorry, 0 trustCompiler, 0 custom axioms)."

private def renderReceipts (indent : String) (res : PsakResult) : String :=
  let lines := res.receipts.map (fun c => s!"{indent}- {c.source}: {c.principle}")
  String.intercalate "\n" lines

private def renderResolution (title : String) (res : HalachicResolution) : String :=
  let disputes := res.activeDisputes
  let disputeSummary :=
    if disputes.isEmpty then "None (L'Kuli Alma)"
    else String.intercalate "; " (disputes.map (fun d => s!"{d.title} [{d.source}]"))
  let posBlocks := res.positions.map fun pos =>
    let header :=
      if pos.assumptions.isEmpty then
        s!"  * [Unconditional — L'Kuli Alma] -> {pos.result.ruling.pretty}"
      else
        let assumps := String.intercalate " AND " (pos.assumptions.map fun c =>
          s!"{String.intercalate ", " c.anchors} ({c.label})")
        s!"  * [{assumps}] -> {pos.result.ruling.pretty}"
    let boundStr :=
      if pos.result.posekBoundaries.isEmpty then ""
      else
        let qs := pos.result.posekBoundaries.map (fun b =>
          s!"      [POSEK BOUNDARY] ({b.citation.source}): {b.question}")
        "\n" ++ String.intercalate "\n" qs
    header ++ boundStr ++ "\n" ++ renderReceipts "      " pos.result
  s!"=== {title} ===\n  Active Disputes: {disputeSummary}\n{String.intercalate "\n" posBlocks}\n"

def main : IO Unit := do
  -- 1. Chanan b'She'ar Issurim inside exact Mechaber vs. Rema divergence window (YD 92:4)
  -- Drop = 2mL non-kosher fat on 50mL chicken piece (< 120mL!), rest of pot = 1000mL
  -- Notice: 60 * 2 = 120 <= 1000 < 60 * (50 + 2) = 3120!
  let chananSplit : ChananDropScenario :=
    { dropKind := .otherTorahIssur, dropVol := 2, pieceVol := 50, restOfPotVol := 1000, stirredOrCovered := false }

  -- 2. Same scenario, EXCEPT pot was stirred/covered -> saves entire pot L'Kuli Alma!
  let chananStirred : ChananDropScenario :=
    { chananSplit with stirredOrCovered := true }

  -- 3. Same scenario under Hefsed Merubah -> Rema side surfaces PosekBoundary!
  let chananHefsed : ChananDropScenario :=
    { chananSplit with hefsedMerubah := true }

  -- 4. Multi-ingredient soup pot with a whole insect (Beryah, 1mL in 5000mL soup)
  let soupWithBeryah : CookedPot :=
    { ingredients := [
        ⟨"chicken broth", .permitted, 4000, false, false, false⟩,
        ⟨"vegetables",    .permitted, 1000, false, false, false⟩,
        ⟨"whole insect",  .forbidden .maachalosAsuros .doraisa, 1, true, false, false⟩
      ] }

  -- 5. Nat bar Nat d'Heteira L'Chatchila: clean Ben Yomo dairy pot -> pareve pasta -> eaten with meat
  let cleanBenYomoDairyPot : Utensil := ⟨.dairy, true, false⟩
  let cleanEinoBenYomoDairyPot : Utensil := ⟨.dairy, false, false⟩
  let cleanBenYomoTreifPot : Utensil := ⟨.nonKosherIssur .maachalosAsuros, true, false⟩

  IO.println (renderResolution "A1. Non-kosher fat drop (2mL) on 50mL piece in 1000mL unstirred pot (YD 92:4)"
    (evalChananResolution chananSplit))
  IO.println (renderResolution "A2. Same drop, but pot was stirred/covered (YD 92:1–2)"
    (evalChananResolution chananStirred))
  IO.println (renderResolution "A3. Same unstirred drop with Hefsed Merubah (YD 92:4 Posek Boundary)"
    (evalChananResolution chananHefsed))
  IO.println (renderResolution "A4. 5000mL soup pot containing 1mL whole insect (Beryah, YD 100:1)"
    ⟨[⟨[], combineVerdicts [evalCookedPotBitul soupWithBeryah]⟩]⟩)
  IO.println (renderResolution "A5. Pareve pasta in clean Ben Yomo dairy pot, eaten with meat L'Chatchila (YD 95:2)"
    (evalNatBarNatResolution cleanBenYomoDairyPot false .meat .lchatchila))
  IO.println (renderResolution "A6. Onions (Charif) in clean Ben Yomo dairy pot, eaten with meat B'Dieved (YD 96:1)"
    (evalNatBarNatResolution cleanBenYomoDairyPot true .meat .bdieved))
  IO.println (renderResolution "A7. Onions (Charif) in clean Eino Ben Yomo dairy pot, eaten with meat (YD 96 / 103:6)"
    (evalNatBarNatResolution cleanEinoBenYomoDairyPot true .meat .bdieved))
  IO.println (renderResolution "A8. Pareve pasta in clean Ben Yomo Treif pot (Nat bar Nat d'Issura, YD 95:1)"
    (evalNatBarNatResolution cleanBenYomoTreifPot false .pareve .bdieved))
