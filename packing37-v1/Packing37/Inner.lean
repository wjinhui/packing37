import Packing37.InnerAnnuli

namespace Packing37.Fixed

open scoped BigOperators

/-- Numerical exclusions used by the geometric case split. Each cycle callback gets
its exact radial coverage and fee budget, without needing to recover either itself. -/
structure InnerExclusions {n : ℕ} (p : Fin n → ℂ) : Prop where
  cycle0 : ∀ I : Finset (Fin n), I.Nonempty →
    (∀ i ∈ I, (Band.mk 300000 cap).Contains ‖p i‖) →
    360000 + (∑ i ∈ I, fee 18800 0 ‖p i‖) ≤ (I.card : ℝ) * 18940 → False
  cycle1 : ∀ I : Finset (Fin n), I.Nonempty →
    (∀ i ∈ I, (Band.mk 200000 300000).Contains ‖p i‖ ∨ (Band.mk 700000 cap).Contains ‖p i‖) →
    360000 + (∑ i ∈ I, fee 17800 10000 ‖p i‖) ≤ (I.card : ℝ) * 19390 → False
  cycle2 : ∀ I : Finset (Fin n), I.Nonempty →
    (∀ i ∈ I, (Band.mk 150000 200000).Contains ‖p i‖ ∨ (Band.mk 800000 cap).Contains ‖p i‖) →
    360000 + (∑ i ∈ I, fee 17800 10000 ‖p i‖) ≤ (I.card : ℝ) * 19390 → False
  cycle3 : ∀ I : Finset (Fin n), I.Nonempty →
    (∀ i ∈ I, (Band.mk 850000 cap).Contains ‖p i‖) →
    360000 + (∑ i ∈ I, fee 16950 0 ‖p i‖) ≤ (I.card : ℝ) * 19570 → False
  upper : UpperAnnulusBound
  anchor : ∀ (I : Finset (Fin n)) (i : Fin n), i ∈ I → (I.card = 19 ∨ I.card = 20) →
    radius low < ‖p i‖ → ‖p i‖ < radius high →
    (∀ j ∈ I, (Band.mk 850000 cap).Contains ‖p j‖) →
    (∀ j ∈ I, radius low < ‖p j‖ → ‖p i‖ ≤ ‖p j‖) →
    (∑ j ∈ I, tariff ‖p j‖) ≤ (I.card : ℝ) - 18 → False

private theorem one_le_add_norm {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    {i j : Fin n} (hij : i ≠ j) : 1 ≤ ‖p i‖ + ‖p j‖ :=
  (hp _ _ hij).trans (norm_sub_le _ _)

private theorem sum_centralFee_le {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (I : Finset (Fin n)) (bonus : ℕ) : ∑ i ∈ I, centralFee ‖p i‖ bonus ≤ (bonus : ℝ) := by
  let S := I.filter fun i => ‖p i‖ ≤ radius 300000
  have hcard : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra! hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    norm_num [radius] at hi' hj'
    linarith [one_le_add_norm hp hij]
  have hcard' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
  unfold centralFee
  rw [← Finset.sum_filter]
  change (∑ _ ∈ S, (bonus : ℝ)) ≤ _
  simpa only [Finset.sum_const, nsmul_eq_mul, one_mul] using
    mul_le_mul_of_nonneg_right hcard' (Nat.cast_nonneg bonus : (0 : ℝ) ≤ bonus)

private theorem sum_fee_le {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) (I : Finset (Fin n))
    (price bonus : ℕ) {budget : ℝ} (hbudget : ∑ i ∈ I, tariff ‖p i‖ ≤ budget) :
    ∑ i ∈ I, fee price bonus ‖p i‖ ≤ (price : ℝ) * budget + (bonus : ℝ) := by
  simp only [fee, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg price))
    (sum_centralFee_le hp I bonus)

private theorem two_band_cover {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    {I : Finset (Fin n)} {i : Fin n} {a b : Band} (ha : a.Contains ‖p i‖)
    (hb : ∀ j ∈ I, ‖p j‖ ≤ radius b.hi) (hsplit : radius a.hi + radius b.lo = 1) :
    ∀ j ∈ I, a.Contains ‖p j‖ ∨ b.Contains ‖p j‖ := by
  intro j hj
  by_cases hji : j = i
  · exact Or.inl (hji.symm ▸ ha)
  · exact Or.inr ⟨by linarith [one_le_add_norm hp hji, ha.2], hb j hj⟩

/-- Once the innermost point is removed, use the last periodic exclusion or choose
an anchor among the points above the low annulus. -/
private theorem no_reduced_configuration {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (exclude : InnerExclusions p) (J : Finset (Fin n)) (hsize : 19 ≤ J.card)
    (hJ : ∀ j ∈ J, (Band.mk 850000 cap).Contains ‖p j‖)
    (hbudget : ∑ j ∈ J, tariff ‖p j‖ ≤ (J.card : ℝ) - 18) : False := by
  classical
  by_cases h21 : 21 ≤ J.card
  · refine exclude.cycle3 J (Finset.card_pos.mp (by omega)) hJ ?_
    have h21' : (21 : ℝ) ≤ J.card := by exact_mod_cast h21
    have hf := sum_fee_le hp J 16950 0 hbudget
    norm_num1 at hf
    linarith only [hf, h21']
  have h19or20 : J.card = 19 ∨ J.card = 20 := by omega
  let L := J.filter fun j => ‖p j‖ ≤ radius low
  let U := J.filter fun j => radius low < ‖p j‖
  have hL : L.card ≤ 6 := low_annulus_card_le hp L (fun j hj =>
    ⟨(hJ j (Finset.mem_filter.mp hj).1).1, (Finset.mem_filter.mp hj).2⟩)
  have hpartition : L.card + U.card = J.card := by
    simpa only [L, U, not_le] using J.card_filter_add_card_filter_not (fun j => ‖p j‖ ≤ radius low)
  have hU : 13 ≤ U.card := by omega
  obtain ⟨i, hi, hmin⟩ := U.exists_min_image (fun j => ‖p j‖) (Finset.card_pos.mp (by omega))
  by_cases hhigh : radius high ≤ ‖p i‖
  · refine upper_annulus_false hp exclude.upper U hU (fun j hj =>
      ⟨hhigh.trans (hmin j hj), (hJ j (Finset.mem_filter.mp hj).1).2⟩) ?_
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j => radius low < ‖p j‖) J) (fun j _ _ => tariff_nonneg ‖p j‖)
    have hL' : (L.card : ℝ) ≤ 6 := by exact_mod_cast hL
    have hpartition' : (L.card : ℝ) + U.card = J.card := by exact_mod_cast hpartition
    linarith
  · have hi' := Finset.mem_filter.mp hi
    exact exclude.anchor J i hi'.1 h19or20 hi'.2 (lt_of_not_ge hhigh) hJ
      (fun j hj hlow => hmin j (Finset.mem_filter.mpr ⟨hj, hlow⟩)) hbudget

/-- Sections 4–5: radial case split from the original inner budget to the certified
periodic and fixed-anchor instances. -/
theorem no_inner_configuration {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (I : Finset (Fin n)) (hsize : 20 ≤ I.card) (hcap : ∀ i ∈ I, ‖p i‖ ≤ radius cap)
    (hbudget : ∑ i ∈ I, tariff ‖p i‖ ≤ (I.card : ℝ) - 19) (exclude : InnerExclusions p) : False := by
  classical
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hsize' : (20 : ℝ) ≤ I.card := by exact_mod_cast hsize
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image (fun j => ‖p j‖) hI
  by_cases h300 : radius 300000 ≤ ‖p i‖
  · refine exclude.cycle0 I hI (fun j hj => ⟨h300.trans (hmin j hj), hcap j hj⟩) ?_
    have hf := sum_fee_le hp I 18800 0 hbudget
    norm_num1 at hf
    linarith only [hf, hsize']
  have hcentral : 360000 + (∑ j ∈ I, fee 17800 10000 ‖p j‖) ≤ (I.card : ℝ) * 19390 := by
    have hf := sum_fee_le hp I 17800 10000 hbudget
    norm_num1 at hf
    linarith only [hf, hsize']
  by_cases h200 : radius 200000 ≤ ‖p i‖
  · exact exclude.cycle1 I hI (two_band_cover hp ⟨h200, le_of_not_ge h300⟩ hcap
      (by norm_num [radius])) hcentral
  by_cases h150 : radius 150000 ≤ ‖p i‖
  · exact exclude.cycle2 I hI (two_band_cover hp ⟨h150, le_of_not_ge h200⟩ hcap
      (by norm_num [radius])) hcentral
  let J := I.erase i
  have hcard : J.card + 1 = I.card := Finset.card_erase_add_one hi
  refine no_reduced_configuration hp exclude J (by omega) (fun j hj => ?_) ?_
  · have hj' := Finset.mem_erase.mp hj
    have htri := one_le_add_norm hp hj'.1
    refine ⟨?_, hcap j hj'.2⟩
    have hsmall := lt_of_not_ge h150
    norm_num [radius] at hsmall ⊢
    linarith
  · have hsum := Finset.sum_erase_add I (fun j => tariff ‖p j‖) hi
    change (∑ j ∈ J, tariff ‖p j‖) + _ = _ at hsum
    have hcard' : (J.card : ℝ) + 1 = I.card := by exact_mod_cast hcard
    linarith [tariff_nonneg ‖p i‖]

end Packing37.Fixed
