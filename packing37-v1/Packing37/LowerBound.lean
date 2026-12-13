import Packing37.CenterCycles
import Packing37.Inner

namespace Packing37.Fixed

private lemma anchor_band_last (a : AnchorCase) : a.bands.get a.endpoint = a.anchor := by
  exact Vector.getElem_push_eq

private lemma anchor_band_ordinary (a : AnchorCase) (i : Fin a.grid.length) :
    a.bands.get i.castSucc = (bandsOf a.grid).get i := by
  exact Vector.getElem_push_lt i.isLt

private lemma anchor_letter_mem (a : AnchorCase) (i : Fin a.grid.length) :
    i.castSucc ∈ a.letters := by
  apply Array.mem_map.mpr
  exact ⟨i, Array.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩, rfl⟩

private lemma anchor_valid (a : AnchorCase) (ha : a.check = true)
    (i : Fin (a.grid.length + 1)) : (a.bands.get i).Valid := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show Fin.last a.grid.length = a.endpoint from rfl, anchor_band_last]
    exact (a.check_facts ha).1
  · rw [anchor_band_ordinary]
    exact a.grid_valid ha (bandsOf_mem _ _)

private theorem anchor_excluded (checks : ChecksValid) {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (I : Finset (Fin n)) (root : Fin n) (hroot : root ∈ I) (hK : I.card = 19 ∨ I.card = 20)
    (hrl : radius low < ‖p root‖) (hrh : ‖p root‖ < radius high)
    (hband : ∀ j ∈ I, (Band.mk 850000 cap).Contains ‖p j‖)
    (hmin : ∀ j ∈ I, radius low < ‖p j‖ → ‖p root‖ ≤ ‖p j‖)
    (hbudget : ∑ j ∈ I, tariff ‖p j‖ ≤ (I.card : ℝ) - 18) : False := by
  classical
  obtain ⟨a, ha, haRoot⟩ := anchorCases_cover hrl.le hrh.le
  have hcheck := anchorCases_check ha
  have hex (i : ↥I) : ∃ l : Fin a.grid.length, ((bandsOf a.grid).get l).Contains ‖p i‖ := by
    apply bandsOf_exists
    by_cases hl : ‖p i‖ ≤ radius low
    · exact a.cover_lower hcheck (hband i i.property).1 hl
    · exact a.cover_upper hcheck (haRoot.1.trans (hmin i i.property (lt_of_not_ge hl)))
        (hband i i.property).2
  choose ordinary ho using hex
  let label (i : ↥I) := if i.val = root then a.endpoint else (ordinary i).castSucc
  have hcontains (i : ↥I) : (a.bands.get (label i)).Contains ‖p i‖ := by
    unfold label
    split
    · rename_i he
      simpa [anchor_band_last, he] using haRoot
    · rw [anchor_band_ordinary]
      exact ho i
  obtain ⟨m, e, c, hm, h₀, hl, hf, hsep, htot⟩ :=
    exists_center_cycle hp I ⟨root, hroot⟩ label (fee a.price 0) (fee_nonneg a.price 0)
  have hEnd : c.letter 0 = a.endpoint := by simp [hl, h₀, label]
  have hOrd (i : Fin (m + 1)) (hi : 0 < i) : c.letter i = (ordinary (e i)).castSucc := by
    rw [hl]
    apply ite_eq_right
    intro h
    have he : e i = e 0 := Subtype.ext (by simpa [h₀] using h)
    exact hi.ne' (e.injective he)
  have hLetters (i : Fin (m + 1)) (hi : 0 < i) : c.letter i ∈ a.letters :=
    hOrd i hi ▸ anchor_letter_mem a (ordinary (e i))
  have hNe (i : Fin (m + 1)) (hi : 0 < i) : c.letter i ≠ a.endpoint := by
    rw [hOrd i hi]
    exact Fin.castSucc_ne_last _
  have hContent (i : Fin (m + 1)) : (a.bands.get (c.letter i)).Contains ‖p (e i)‖ := by
    simpa only [hl] using hcontains (e i)
  have hsmall : m = 18 ∨ m = 19 := by omega
  have hgt := anchor_check_gt_budget a hcheck (checks.anchors a ha) c (fun i => ‖p (e i)‖)
    hsmall hEnd hLetters hNe (anchor_valid a hcheck) hContent
    (fun i => (hband (e i) (e i).property).2) (fun i => (hf i).symm) hsep
  have hcard : (I.card : ℝ) = m + 1 := by exact_mod_cast hm.symm
  have hf0 (r : ℝ) : fee a.price 0 r = a.price * tariff r := by
    simp [fee, centralFee]
  rw [htot] at hgt
  simp only [hf0, ← Finset.mul_sum] at hgt
  have hmul := mul_le_mul_of_nonneg_left hbudget (by positivity : (0 : ℝ) ≤ a.price)
  rw [hcard] at hmul
  linarith only [hgt, hmul]

private theorem upper_annulus_bound (checks : ChecksValid) : UpperAnnulusBound := by
  intro r s hr hs a ha hsep
  obtain ⟨i, hi⟩ := bandsOf_exists (upperAnnulus_cover hr.1 hr.2)
  obtain ⟨j, hj⟩ := bandsOf_exists (upperAnnulus_cover hs.1 hs.2)
  have hv (i : Fin upperAnnulusGrid.length) : ((bandsOf upperAnnulusGrid).get i).Valid :=
    valid_of_check upperAnnulus_valid (bandsOf_mem _ _)
  have h := bandEdge_sound (hv i) (hv j) hi hj hr.2 hs.2 upperAnnulusPrice 0 ha (.inl hsep)
  have hbool := checks.upperAnnulus
  unfold upperAnnulusTests at hbool
  have hmem (i : Fin upperAnnulusGrid.length) : i ∈ Array.finRange upperAnnulusGrid.length :=
    Array.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩
  have ht := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp hbool i (hmem i)) j (hmem j)
  have hle : 29409 ≤ bandEdge ((bandsOf upperAnnulusGrid).get i) ((bandsOf upperAnnulusGrid).get j)
      upperAnnulusPrice 0 := by simpa using of_decide_eq_true ht
  exact (by exact_mod_cast hle : (29409 : ℝ) ≤ _).trans h

private theorem actual_exclusions (checks : ChecksValid) {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) : InnerExclusions p := by
  have h0 : cycle0 ∈ cycleCases := by simp [cycleCases]
  have h1 : cycle1 ∈ cycleCases := by simp [cycleCases]
  have h2 : cycle2 ∈ cycleCases := by simp [cycleCases]
  have h3 : cycle3 ∈ cycleCases := by simp [cycleCases]
  refine ⟨?_, ?_, ?_, ?_, upper_annulus_bound checks, anchor_excluded checks hp⟩
  · intro I hn h hs
    exact cycle_impossible_of_grid hp cycle0 (checks.cycles _ h0) cycle0_check I hn
      (fun i hi => (h i hi).2) (fun i hi => cycle0.cover_core cycle0_check (h i hi)) hs
  · intro I hn h hs
    refine cycle_impossible_of_grid hp cycle1 (checks.cycles _ h1) cycle1_check I hn ?_ ?_ hs
    · intro i hi
      rcases h i hi with hl | hu
      · exact hl.2.trans (radius_mono (by decide))
      · exact hu.2
    · intro i hi
      rcases h i hi with hl | hu
      · exact cycle1.cover_core cycle1_check hl
      · exact cycle1.cover_outer cycle1_check hu.1 hu.2
  · intro I hn h hs
    refine cycle_impossible_of_grid hp cycle2 (checks.cycles _ h2) cycle2_check I hn ?_ ?_ hs
    · intro i hi
      rcases h i hi with hl | hu
      · exact hl.2.trans (radius_mono (by decide))
      · exact hu.2
    · intro i hi
      rcases h i hi with hl | hu
      · exact cycle2.cover_core cycle2_check hl
      · exact cycle2.cover_outer cycle2_check hu.1 hu.2
  · intro I hn h hs
    exact cycle_impossible_of_grid hp cycle3 (checks.cycles _ h3) cycle3_check I hn
      (fun i hi => (h i hi).2) (fun i hi => cycle3.cover_core cycle3_check (h i hi)) hs

end Packing37.Fixed

namespace Packing37

open Fixed

/-- Every packing at the curved-hexagonal radius has exactly eighteen centers in the
outer shell. This does not assert that all those centers originally lie on the wall. -/
theorem packing37_outer_card_of_checks (checks : ChecksValid) {p : Fin 37 → ℂ}
    (hp : Separated p) (hB : ∀ i, ‖p i‖ ≤ B) :
    (outerIndices p).card = 18 := by
  have houter := outer_card_le hp hB
  by_contra! hne
  have hK : 20 ≤ (innerIndices p).card := by
    have h := outer_card_add_inner_card p
    omega
  have hbudget := inner_charge_budget hp hB tariff (fun r _ _ => ⟨tariff_nonneg r, tariff_le_one r⟩)
    (fun _ => tariff_gap) (fun r s _ hr _ hs hfr hfs => ?_)
  · have hc : (18 : ℝ) - (outerIndices p).card = (innerIndices p).card - 19 := by
      have h := outer_card_add_inner_card p
      exact_mod_cast (show (18 : ℤ) - (outerIndices p).card = (innerIndices p).card - 19 by omega)
    rw [hc] at hbudget
    exact no_inner_configuration hp (innerIndices p) hK
      (fun i hi => ((mem_innerIndices.mp hi).trans C_lt_cap).le) hbudget (actual_exclusions checks hp)
  · have hrl : radius splitRadius ≤ r := by
      by_contra! h
      rw [tariff_eq_zero h] at hfr
      exact (lt_irrefl _ hfr)
    have hsl : radius splitRadius ≤ s := by
      by_contra! h
      rw [tariff_eq_zero h] at hfs
      exact (lt_irrefl _ hfs)
    have hv : (Band.mk splitRadius cap).Valid := by norm_num [Band.Valid, splitRadius, cap]
    exact gap_mono (gapBand_sound hv hv ⟨hrl, (hr.trans C_lt_cap).le⟩ ⟨hsl, (hs.trans C_lt_cap).le⟩)
      (by exact_mod_cast checks.chargedAnnulus)

/-- If all 37 centers lie strictly inside radius `B`, no unit-separated packing exists. -/
theorem no_packing37_inside_B_of_checks (checks : ChecksValid) {p : Fin 37 → ℂ}
    (hp : Separated p) (hB : ∀ i, ‖p i‖ < B) : False := by
  have h₁ := packing37_outer_card_of_checks checks hp (fun i => (hB i).le)
  have h₂ := outer_card_le_of_strict hp hB
  omega

end Packing37
