module

public import Packing37.GapCore
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

namespace Packing37.Fixed

lemma le_ceilDiv_mul (a b : ℤ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := Int.ediv_mul_add_emod (a + b - 1) b
  have h' := Int.emod_lt_of_pos (a + b - 1) hb
  unfold ceilDiv
  omega

lemma double_sound {x : ℝ} {y : ℤ} (hy : (y : ℝ) / (scale : ℝ) ≤ Real.cos x) :
    (double y : ℝ) / (scale : ℝ) ≤ Real.cos (2 * x) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  unfold double
  split
  · simpa [hs.ne'] using Real.neg_one_le_cos (2 * x)
  · rename_i hn
    have hy₀ : 0 ≤ (y : ℝ) / (scale : ℝ) :=
      div_nonneg (Int.cast_nonneg (Int.not_lt.mp hn)) hs.le
    have hsq : ((y : ℝ) / (scale : ℝ)) ^ 2 ≤ (Real.cos x) ^ 2 :=
      pow_le_pow_left₀ hy₀ hy 2
    have hdiv : (((2 * y * y) / scale : ℤ) : ℝ) * (scale : ℝ) ≤ 2 * (y : ℝ) * y := by
      exact_mod_cast Int.ediv_mul_le (2 * y * y) (by decide : scale ≠ 0)
    have hround : (((2 * y * y) / scale : ℤ) : ℝ) / (scale : ℝ) ≤
        2 * ((y : ℝ) / (scale : ℝ)) ^ 2 := by
      apply (div_le_iff₀ hs).2
      rw [div_pow, mul_div_assoc' ]
      calc
        _ ≤ (2 * (y : ℝ) * y) / (scale : ℝ) := (le_div_iff₀ hs).2 hdiv
        _ = _ := by field_simp
    push_cast
    rw [sub_div, div_self hs.ne', Real.cos_two_mul]
    linarith

lemma doubleN_sound (n : ℕ) {x : ℝ} {y : ℤ} (hy : (y : ℝ) / (scale : ℝ) ≤ Real.cos x) :
    (doubleN n y : ℝ) / (scale : ℝ) ≤ Real.cos ((2 : ℝ) ^ n * x) := by
  induction n generalizing x y with
  | zero => simpa [doubleN] using hy
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih (double_sound hy)

lemma cosFloor_sound (d : ℕ) :
    (cosFloor d : ℝ) / (scale : ℝ) ≤ Real.cos ((d : ℝ) * Real.pi / 180000) := by
  let x := ceilDiv ((d : ℤ) * piUp) divisor
  let t : ℝ := (d : ℝ) * Real.pi / (180000 * 4096)
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have harg : (2 : ℝ) ^ 12 * t = (d : ℝ) * Real.pi / 180000 := by dsimp [t]; ring
  have hc : (d : ℝ) * (piUp : ℝ) ≤ (x : ℝ) * (divisor : ℝ) := by
    exact_mod_cast le_ceilDiv_mul ((d : ℤ) * piUp) divisor (by decide)
  have hpi : Real.pi * (scale : ℝ) ≤ (piUp : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num [scale, piUp] at *
    linarith
  have hxt : t ≤ (x : ℝ) / (scale : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpi (show (0 : ℝ) ≤ d by positivity)
    apply (le_div_iff₀ hs).2
    dsimp [t]
    norm_num [scale, divisor, piUp] at hc h ⊢
    linarith
  have hc' : (x : ℝ) * x ≤ (ceilDiv (x * x) (2 * scale) : ℝ) * (2 * (scale : ℝ)) := by
    exact_mod_cast le_ceilDiv_mul (x * x) (2 * scale) (by decide)
  have hr : t ^ 2 / 2 ≤ (ceilDiv (x * x) (2 * scale) : ℝ) / (scale : ℝ) := by
    have h : t ^ 2 ≤ ((x : ℝ) / (scale : ℝ)) ^ 2 := pow_le_pow_left₀ ht hxt 2
    have hh : t ^ 2 ≤ (x : ℝ) ^ 2 / (scale : ℝ) ^ 2 := h.trans_eq (div_pow ..)
    have hm := (le_div_iff₀ (sq_pos_of_pos hs)).1 hh
    apply (le_div_iff₀ hs).2
    norm_num [scale] at hm hc' ⊢
    nlinarith
  have hseed : ((scale - ceilDiv (x * x) (2 * scale) : ℤ) : ℝ) / (scale : ℝ) ≤
      Real.cos t := by
    push_cast
    rw [sub_div, div_self hs.ne']
    exact (by linarith : 1 - _ ≤ 1 - t ^ 2 / 2).trans Real.one_sub_sq_div_two_le_cos
  rw [← harg]
  exact doubleN_sound 12 hseed

lemma cosAt_sound (d : ℕ) (hd : d ≤ 180000) :
    (cosAt d : ℝ) / (scale : ℝ) ≤ Real.cos ((d : ℝ) * Real.pi / 180000) := by
  have hi : d < 180001 := Nat.lt_succ_of_le hd
  have hh : cosTable[d] = cosFloor d := Vector.getElem_ofFn hi
  rw [cosAt, dite_eq_left hi, hh]
  exact cosFloor_sound d

end Packing37.Fixed
