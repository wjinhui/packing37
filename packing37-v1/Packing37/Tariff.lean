module

public import Packing37.GridCore
public import Packing37.GapTable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

namespace Packing37.Fixed

noncomputable section

private lemma wall_cos_test :
    2 * sq wall * (scale + cosFloor 160000) > sq one * scale := by decide

lemma B_lt_wall : B < radius wall := by
  have hr : 0 < radius wall := by norm_num [radius, wall]
  have h := cosFloor_sound 160000
  norm_num at h
  have harg : (160000 : ℝ) * Real.pi / 180000 = Real.pi - 2 * (Real.pi / 18) := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_two_mul'] at h
  have hcos : (cosFloor 160000 : ℝ) / (scale : ℝ) ≤ 2 * Real.sin (Real.pi / 18) ^ 2 - 1 := by
    linarith only [h, Real.sin_sq_add_cos_sq (Real.pi / 18)]
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left hcos 1)
    (by positivity : 0 ≤ 2 * radius wall ^ 2)
  have htest : (1 : ℝ) < 2 * radius wall ^ 2 * ((scale : ℝ) + (cosFloor 160000 : ℝ)) / (scale : ℝ) := by
    have h' : ((one : ℝ) * one) * (scale : ℝ) <
        2 * ((wall : ℝ) * wall) * ((scale : ℝ) + (cosFloor 160000 : ℝ)) := by
      have hh := wall_cos_test
      unfold sq at hh
      exact_mod_cast hh
    norm_num [radius, one, scale] at h' ⊢
    linarith only [h']
  have hsq : (1 : ℝ) ^ 2 < (radius wall * (2 * Real.sin (Real.pi / 18))) ^ 2 := by
    norm_num only [one_pow]
    refine htest.trans_le ?_
    convert hu using 1 <;> (norm_num [scale]; ring)
  have hpos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hmul : 1 < radius wall * (2 * Real.sin (Real.pi / 18)) :=
    (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.sin (Real.pi / 18))).2 hmul

lemma C_lt_cap : C < radius cap := by
  have h := one_div_le_one_div_of_le B_pos B_lt_wall.le
  have h' : radius wall - 1 / radius wall < radius cap := by norm_num [radius, wall, cap]
  exact (sub_le_sub B_lt_wall.le h).trans_lt h'

def wallCos (r : ℝ) : ℝ := (radius wall ^ 2 + r ^ 2 - 1) / (2 * radius wall * r)
def wallAngle (r : ℝ) : ℝ := Real.arccos (wallCos r) * 180000 / Real.pi

def tariff (r : ℝ) : ℝ :=
  if r < radius splitRadius then 0 else min 1 (max 0 ((wallAngle r - 10000) / 10000))

lemma tariff_nonneg (r : ℝ) : 0 ≤ tariff r := by
  unfold tariff; split <;> positivity

lemma tariff_le_one (r : ℝ) : tariff r ≤ 1 := by
  unfold tariff
  split
  · norm_num
  · exact min_le_left ..

lemma tariff_eq_zero {r : ℝ} (hr : r < radius splitRadius) : tariff r = 0 := ite_eq_left hr

private lemma wallAngle_spec {r : ℝ} (hl : radius splitRadius ≤ r) (hh : r ≤ radius cap) :
    0 ≤ wallAngle r ∧ wallAngle r ≤ 180000 ∧ sepSq (radius wall) r (wallAngle r) = 1 := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num [radius, splitRadius]) hl
  have hw : 0 < radius wall := by norm_num [radius, wall]
  have hmul : 0 < 2 * radius wall * r := by positivity
  have h₁ : -1 ≤ wallCos r := by
    apply (le_div_iff₀ hmul).2
    have h : 1 ≤ radius wall + r := by
      linarith [show (1 : ℝ) ≤ radius wall + radius splitRadius by norm_num [radius, wall, splitRadius]]
    nlinarith [(sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mpr h]
  have h₂ : wallCos r ≤ 1 := by
    apply (div_le_iff₀ hmul).2
    have h' : 0 ≤ radius wall - r := by linarith [show radius cap ≤ radius wall by norm_num [radius, cap, wall]]
    have h'' : radius wall - r ≤ 1 := by
      linarith [show radius wall - radius splitRadius ≤ 1 by norm_num [radius, wall, splitRadius]]
    nlinarith [(sq_le_sq₀ h' (by norm_num : (0 : ℝ) ≤ 1)).mpr h'']
  refine ⟨div_nonneg (mul_nonneg (Real.arccos_nonneg _) (by norm_num)) Real.pi_pos.le, ?_, ?_⟩
  · apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.arccos_le_pi (wallCos r)]
  · have harg : wallAngle r * Real.pi / 180000 = Real.arccos (wallCos r) := by
      unfold wallAngle
      field_simp [Real.pi_ne_zero]
    rw [sepSq, harg, Real.cos_arccos h₁ h₂, wallCos]
    field_simp [hw.ne', hr.ne']
    ring

private lemma wallAngle_mono {r s : ℝ} (hlo : radius splitRadius ≤ r) (hrs : r ≤ s)
    (hhi : s ≤ radius cap) : wallAngle r ≤ wallAngle s := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num [radius, splitRadius]) hlo
  have hs : 0 < s := hr.trans_le hrs
  have hw : 0 < radius wall := by norm_num [radius, wall]
  have hc : r * s ≤ radius cap ^ 2 := by
    simpa only [pow_two] using mul_le_mul (hrs.trans hhi) hhi hs.le
      (by norm_num [radius, cap] : 0 ≤ radius cap)
  have hp : 0 ≤ radius wall ^ 2 - 1 - r * s := by
    linarith [show radius cap ^ 2 ≤ radius wall ^ 2 - 1 by norm_num [radius, cap, wall]]
  have h : wallCos s ≤ wallCos r := by
    unfold wallCos
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * radius wall * s)
      (by positivity : 0 < 2 * radius wall * r)).2
    have hh := mul_nonneg (show 0 ≤ 2 * radius wall by positivity) (mul_nonneg (sub_nonneg.mpr hrs) hp)
    rw [← sub_nonneg]
    convert hh using 1; ring
  unfold wallAngle
  gcongr

lemma tariff_mono {r s : ℝ} (hrs : r ≤ s) (hs : s ≤ radius cap) : tariff r ≤ tariff s := by
  by_cases hr : r < radius splitRadius
  · rw [tariff_eq_zero hr]
    exact tariff_nonneg s
  · have hs' := not_lt.mpr ((not_lt.mp hr).trans hrs)
    unfold tariff
    rw [ite_eq_right hr, ite_eq_right hs']
    exact min_le_min_left _ (max_le_max_left _ (by linarith [wallAngle_mono (not_lt.mp hr) hrs hs]))

lemma tariff_gap {r : ℝ} (hr : 0 ≤ r) (hC : r < C) (hf : 0 < tariff r) :
    Gap B r (10000 * (1 + tariff r)) := by
  have hl : radius splitRadius ≤ r := by
    by_contra! h
    rw [tariff_eq_zero h] at hf
    exact (lt_irrefl _ hf)
  have hw := wallAngle_spec hl (hC.trans C_lt_cap).le
  have hg : Gap (radius wall) r (wallAngle r) :=
    gap_of_sepSq_le_one (by norm_num [radius, wall])
      (lt_of_lt_of_le (by norm_num [radius, splitRadius]) hl) hw.2.1 hw.2.2.le
  have hf' : 0 < (wallAngle r - 10000) / 10000 := by
    unfold tariff at hf
    rw [ite_eq_right (not_lt.mpr hl)] at hf
    have hh := hf.trans_le (min_le_right ..)
    exact (lt_max_iff.mp hh).resolve_left (lt_irrefl 0)
  have hpay : 10000 * (1 + tariff r) ≤ wallAngle r := by
    unfold tariff
    rw [ite_eq_right (not_lt.mpr hl), max_eq_right hf'.le]
    linarith [min_le_right (1 : ℝ) ((wallAngle r - 10000) / 10000)]
  intro a ha hsep
  exact hpay.trans (hg a ha (hsep.trans (sepSq_mono_radius hr (hC.trans C_lt_B).le B_lt_wall.le a)))

end

lemma baseFee_sound {x price : ℕ} {r : ℝ} (hx : radius x ≤ r) (hr : r ≤ radius cap) :
    (baseFee x price : ℝ) ≤ (price : ℝ) * tariff r := by
  have hp : (0 : ℝ) ≤ price := by positivity
  unfold baseFee
  split
  · simpa using mul_nonneg hp (tariff_nonneg r)
  · rename_i hn
    have hl : radius splitRadius ≤ radius x := by
      unfold radius
      gcongr
      exact Nat.le_of_not_gt hn
    have hh := wallAngle_spec hl (hx.trans hr)
    have hg := gapPoint_sound (by decide : 0 < wall)
      (lt_of_lt_of_le (by decide : 0 < splitRadius) (Nat.le_of_not_gt hn)) _ hh.1 hh.2.2.ge
    have hc : ((min 10000 (gapPoint wall x - 10000) : ℕ) : ℝ) / 10000 ≤ tariff (radius x) := by
      unfold tariff
      rw [ite_eq_right (not_lt_of_ge hl)]
      push_cast
      apply le_min
      · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).2
        rw [one_mul]
        exact min_le_left ..
      · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).2
        refine (min_le_right _ _).trans ?_
        by_cases hk : 10000 ≤ gapPoint wall x
        · rw [Nat.cast_sub hk]
          have hb := le_max_right (0 : ℝ) ((wallAngle (radius x) - 10000) / 10000)
          linarith
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hk), Nat.cast_zero]
          positivity
    have hd : (((price * min 10000 (gapPoint wall x - 10000) / 10000 : ℕ) : ℝ) * 10000) ≤
        (price : ℝ) * (min 10000 (gapPoint wall x - 10000) : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (price * min 10000 (gapPoint wall x - 10000)) 10000
    calc
      _ ≤ (price : ℝ) * (((min 10000 (gapPoint wall x - 10000) : ℕ) : ℝ) / 10000) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).2 hd
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc.trans (tariff_mono hx hr)) hp

end Packing37.Fixed
