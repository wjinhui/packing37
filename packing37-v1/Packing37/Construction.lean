import Packing37.Polar

namespace Packing37

noncomputable section

-- One angular step in the construction is ten degrees.
private def step : ℝ := Real.pi / 18

private theorem step_pos : 0 < step := by
  unfold step
  positivity

private theorem two_steps : 2 * step = Real.pi / 9 := by unfold step; ring
private theorem six_steps : 6 * step = Real.pi / 3 := by unfold step; ring

/-- The radius of the outer ring is one unit larger than that of the third inner ring. -/
theorem B_eq_one_add_two_cos : B = 1 + 2 * Real.cos (Real.pi / 9) := by
  have h : Real.sin (3 * step) = 1 / 2 := by
    rw [show 3 * step = Real.pi / 6 by unfold step; ring, Real.sin_pi_div_six]
  rw [Real.sin_three_mul] at h
  have hs : 0 < Real.sin step := by
    apply Real.sin_pos_of_pos_of_lt_pi step_pos
    unfold step
    linarith [Real.pi_pos]
  change 1 / (2 * Real.sin step) = _
  rw [← two_steps, Real.cos_two_mul_eq_one_sub]
  apply (div_eq_iff (by positivity)).2
  linarith only [h]

private theorem half_le_cos_steps {k : ℝ} (hk : 0 ≤ k) (h₆ : k ≤ 6) :
    1 / 2 ≤ Real.cos (k * step) := by
  rw [← Real.cos_pi_div_three]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hk step_pos.le) ?_ ?_
  · linarith [Real.pi_pos]
  · rw [← six_steps]
    exact mul_le_mul_of_nonneg_right h₆ step_pos.le

private theorem two_le_B : 2 ≤ B := by
  rw [B_eq_one_add_two_cos, ← two_steps]
  linarith [half_le_cos_steps (k := 2) (by norm_num) (by norm_num)]

private theorem sepSq_steps (r s d : ℝ) :
    sepSq r s (10000 * d) = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (d * step) := by
  unfold sepSq step
  rw [show 10000 * d * Real.pi / 180000 = d * (Real.pi / 18) by ring]

private theorem reverse_sepSq {r s a : ℝ} (h : 1 ≤ sepSq r s a) : 1 ≤ sepSq s r a := by
  rwa [sepSq_comm]

private theorem same_inner_ring (r : ℝ) (hr : 1 ≤ r) : 1 ≤ sepSq r r (10000 * 6) := by
  rw [sepSq_steps, six_steps, Real.cos_pi_div_three]
  nlinarith [sq_nonneg (r - 1)]

private theorem one_inner_ring (k : ℝ) :
    1 ≤ sepSq 1 (2 * Real.cos (k * step)) (10000 * k) := by
  rw [sepSq_steps, show (1 : ℝ) ^ 2 + (2 * Real.cos (k * step)) ^ 2 -
    2 * 1 * (2 * Real.cos (k * step)) * Real.cos (k * step) = 1 by ring]

private theorem radial_separation (r s : ℝ) (h : 1 ≤ s - r) :
    1 ≤ sepSq r s (10000 * 0) := by
  rw [sepSq_steps, zero_mul, Real.cos_zero]
  nlinarith [sq_nonneg (s - r - 1)]

private theorem middle_inner_rings :
    1 ≤ sepSq (2 * Real.cos step) (2 * Real.cos (2 * step)) (10000 * 3) := by
  have h₁ : 2 * Real.cos step * Real.cos (3 * step) =
      Real.cos (2 * step) + Real.cos (4 * step) := by
    rw [Real.cos_add_cos, show (2 * step + 4 * step) / 2 = 3 * step by ring,
      show (2 * step - 4 * step) / 2 = -step by ring, Real.cos_neg]
    ring
  have h₂ : 2 * Real.cos (2 * step) * Real.cos (4 * step) =
      Real.cos (2 * step) + Real.cos (6 * step) := by
    rw [Real.cos_add_cos, show (2 * step + 6 * step) / 2 = 4 * step by ring,
      show (2 * step - 6 * step) / 2 = -(2 * step) by ring, Real.cos_neg]
    ring
  apply le_of_eq
  symm
  rw [sepSq_steps]
  calc
    _ = 4 * Real.cos step ^ 2 - 4 * Real.cos (2 * step) * Real.cos (4 * step) := by
      linear_combination -4 * Real.cos (2 * step) * h₁
    _ = 4 * Real.cos step ^ 2 - 2 * Real.cos (2 * step) - 2 * Real.cos (6 * step) := by
      linear_combination -2 * h₂
    _ = 1 := by rw [Real.cos_two_mul, six_steps, Real.cos_pi_div_three]; ring

private theorem second_inner_to_outer :
    1 ≤ sepSq (2 * Real.cos step) B (10000 * 1) := by
  apply le_of_eq
  symm
  rw [sepSq_steps, one_mul, B_eq_one_add_two_cos, ← two_steps, Real.cos_two_mul]
  ring

private inductive Ring
  | a | d | e | outer

private def radius : Ring → ℝ
  | .a => 1
  | .d => 2 * Real.cos step
  | .e => 2 * Real.cos (2 * step)
  | .outer => B

private theorem radius_bounds (r : Ring) : 1 ≤ radius r ∧ radius r ≤ B := by
  have h₁ : 1 / 2 ≤ Real.cos step := by
    simpa only [one_mul] using half_le_cos_steps (k := 1) (by norm_num) (by norm_num)
  have h₂ := half_le_cos_steps (k := 2) (by norm_num) (by norm_num)
  have hB := two_le_B
  cases r <;> simp only [radius] <;> constructor <;>
    linarith [Real.cos_le_one step, Real.cos_le_one (2 * step)]

private def minGap : Ring → Ring → ℕ
  | .a, .a | .d, .d | .e, .e => 6
  | .a, .d | .d, .a | .d, .outer | .outer, .d => 1
  | .a, .e | .e, .a | .outer, .outer => 2
  | .d, .e | .e, .d => 3
  | .a, .outer | .outer, .a | .e, .outer | .outer, .e => 0

private theorem minGap_separates (r s : Ring) :
    1 ≤ sepSq (radius r) (radius s) (10000 * (minGap r s : ℝ)) := by
  have ha : 1 ≤ sepSq 1 (2 * Real.cos step) (10000 * 1) := by
    simpa only [one_mul] using one_inner_ring 1
  have he : 1 ≤ sepSq (2 * Real.cos (2 * step)) B (10000 * 0) := by
    apply radial_separation
    rw [B_eq_one_add_two_cos, ← two_steps]
    linarith
  have haB : 1 ≤ sepSq 1 B (10000 * 0) := radial_separation 1 B (by linarith [two_le_B])
  cases r <;> cases s <;> simp only [minGap, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  case a.a => exact same_inner_ring _ (radius_bounds .a).1
  case a.d => exact ha
  case a.e => exact one_inner_ring 2
  case a.outer => exact haB
  case d.a => exact reverse_sepSq ha
  case d.d => exact same_inner_ring _ (radius_bounds .d).1
  case d.e => exact middle_inner_rings
  case d.outer => exact second_inner_to_outer
  case e.a => exact reverse_sepSq (one_inner_ring 2)
  case e.d => exact reverse_sepSq middle_inner_rings
  case e.e => exact same_inner_ring _ (radius_bounds .e).1
  case e.outer => exact he
  case outer.a => exact reverse_sepSq haB
  case outer.d => exact reverse_sepSq second_inner_to_outer
  case outer.e => exact reverse_sepSq he
  case outer.outer =>
    simpa only [radius, show (10000 : ℝ) * 2 = 20000 by norm_num] using sepSq_B_B_20000.ge

-- Each of A, D, E occupies six positions, followed by eighteen outer positions.
private def ringOf (i : Fin 36) : Ring :=
  if i.val < 6 then .a else if i.val < 12 then .d else if i.val < 18 then .e else .outer

private def angle (i : Fin 36) : ℕ :=
  if i.val < 6 then 6 * i.val
  else if i.val < 12 then 6 * (i.val - 6) + 1
  else if i.val < 18 then 6 * (i.val - 12) + 4
  else 2 * (i.val - 18)

private def absDiff (a b : ℕ) : ℕ := a - b + (b - a)
private def circularGap (a b : ℕ) : ℕ := min (absDiff a b) (36 - absDiff a b)

private theorem angle_lt_turn : ∀ i : Fin 36, angle i < 36 := by decide

set_option maxRecDepth 1024 in
private theorem minGap_le_circularGap : ∀ i j : Fin 36, i ≠ j →
    minGap (ringOf i) (ringOf j) ≤ circularGap (angle i) (angle j) := by decide

private theorem circularGap_le_half_turn (a b : ℕ) : circularGap a b ≤ 18 := by
  unfold circularGap
  have hl : min (absDiff a b) (36 - absDiff a b) ≤ absDiff a b := min_le_left _ _
  have hr : min (absDiff a b) (36 - absDiff a b) ≤ 36 - absDiff a b := min_le_right _ _
  omega

private theorem sepSq_at_circularGap (r s : ℝ) (a b : ℕ) (ha : a < 36) (hb : b < 36) :
    sepSq r s (10000 * (a : ℝ) - 10000 * b) = sepSq r s (10000 * (circularGap a b : ℝ)) := by
  have hbound : absDiff a b ≤ 36 := by unfold absDiff; omega
  have h_abs : |(a : ℝ) - b| = (absDiff a b : ℝ) := by
    rcases le_total b a with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)), absDiff,
        Nat.sub_eq_zero_of_le hab, add_zero, Nat.cast_sub hab]
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab)), absDiff,
        Nat.sub_eq_zero_of_le hab, zero_add, Nat.cast_sub hab]
      ring
  rw [← mul_sub, ← sepSq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10000),
    h_abs, circularGap]
  by_cases h : absDiff a b ≤ 36 - absDiff a b
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), Nat.cast_sub hbound, Nat.cast_ofNat, mul_sub,
      show (10000 : ℝ) * 36 = 360000 by norm_num, sepSq_complement]

private def point (i : Fin 36) : ℂ := polar (radius (ringOf i)) (10000 * (angle i : ℝ))

private theorem point_separates (i j : Fin 36) (hij : i ≠ j) :
    1 ≤ ‖point i - point j‖ := by
  have hSq : 1 ≤ ‖point i - point j‖ ^ 2 := by
    unfold point
    rw [norm_sub_polar_sq, sepSq_at_circularGap _ _ _ _ (angle_lt_turn i) (angle_lt_turn j)]
    refine (minGap_separates (ringOf i) (ringOf j)).trans
      (sepSq_mono (zero_le_one.trans (radius_bounds (ringOf i)).1)
        (zero_le_one.trans (radius_bounds (ringOf j)).1) (by positivity) ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast minGap_le_circularGap i j hij) (by norm_num)
    · calc
        _ ≤ (10000 : ℝ) * 18 := mul_le_mul_of_nonneg_left
          (by exact_mod_cast circularGap_le_half_turn (angle i) (angle j)) (by norm_num)
        _ = 180000 := by norm_num
  by_contra! h
  have hh : ‖point i - point j‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ h (norm_nonneg _) (by norm_num)
  rw [one_pow] at hh
  exact (not_lt_of_ge hSq) hh

private theorem point_norm (i : Fin 36) : ‖point i‖ = radius (ringOf i) := by
  exact norm_polar (zero_le_one.trans (radius_bounds (ringOf i)).1) _

/-- The bent hexagonal construction places 37 separated centers in the closed disk of radius `B`. -/
theorem exists_packing_at_B : ∃ p : Fin 37 → ℂ, (∀ i, ‖p i‖ ≤ B) ∧ Separated p := by
  refine ⟨Fin.cases 0 point, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_)
    · change ‖(0 : ℂ)‖ ≤ B
      rw [norm_zero]
      linarith [two_le_B]
    · change ‖point i‖ ≤ B
      exact (point_norm i).le.trans (radius_bounds (ringOf i)).2
  · unfold Separated
    refine Fin.cases ?_ (fun i => ?_) <;> refine Fin.cases ?_ (fun j => ?_)
    · exact fun h => (h rfl).elim
    · change _ → 1 ≤ ‖0 - point j‖
      intro _
      simpa only [zero_sub, norm_neg, point_norm] using (radius_bounds (ringOf j)).1
    · change _ → 1 ≤ ‖point i - 0‖
      intro _
      simpa only [sub_zero, point_norm] using (radius_bounds (ringOf i)).1
    · change i.succ ≠ j.succ → 1 ≤ ‖point i - point j‖
      exact fun h => point_separates i j (fun hij => h (congrArg Fin.succ hij))

end

end Packing37
