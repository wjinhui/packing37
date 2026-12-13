module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section

namespace Packing37

noncomputable section

/-- Radius and angle units are the minimum center separation and one millidegree. -/
def polar (r a : ℝ) : ℂ :=
  ⟨r * Real.cos (a * Real.pi / 180000), r * Real.sin (a * Real.pi / 180000)⟩

def sepSq (r s a : ℝ) : ℝ :=
  r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (a * Real.pi / 180000)

/-- Every nonnegative directed angular difference of separated centers is at least `d`. -/
def Gap (r s d : ℝ) : Prop := ∀ a : ℝ, 0 ≤ a → 1 ≤ sepSq r s a → d ≤ a

def B : ℝ := 1 / (2 * Real.sin (Real.pi / 18))
def C : ℝ := B - 1 / B

def Separated {n : ℕ} (p : Fin n → ℂ) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : ‖polar r a‖ = r := by
  have h : ‖polar r a‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [polar]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (a * Real.pi / 180000)
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp h

theorem norm_sub_polar_sq (r s a b : ℝ) :
    ‖polar r a - polar s b‖ ^ 2 = sepSq r s (a - b) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [polar, Complex.sub_re, Complex.sub_im, sepSq]
  rw [show (a - b) * Real.pi / 180000 = a * Real.pi / 180000 - b * Real.pi / 180000 by ring,
    Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (a * Real.pi / 180000) +
    s ^ 2 * Real.sin_sq_add_cos_sq (b * Real.pi / 180000)

theorem polar_add_int_mul (r a : ℝ) (k : ℤ) : polar r (a + k * 360000) = polar r a := by
  unfold polar
  rw [show (a + (k : ℝ) * 360000) * Real.pi / 180000 =
      a * Real.pi / 180000 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem polar_add_period (r a : ℝ) : polar r (a + 360000) = polar r a := by
  simpa using polar_add_int_mul r a 1

theorem polar_norm_arg (z : ℂ) : polar ‖z‖ (Complex.arg z * 180000 / Real.pi) = z := by
  have h : (Complex.arg z * 180000 / Real.pi) * Real.pi / 180000 = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  apply Complex.ext
  · simpa only [polar, h] using Complex.norm_mul_cos_arg z
  · simpa only [polar, h] using Complex.norm_mul_sin_arg z

/-- This also represents the origin; no nonzero hypothesis on the center is needed. -/
theorem exists_polar (z : ℂ) : ∃ a : ℝ, 0 ≤ a ∧ a < 360000 ∧ polar ‖z‖ a = z := by
  let a := Complex.arg z * 180000 / Real.pi
  have ha : polar ‖z‖ a = z := polar_norm_arg z
  have hlo : -180000 < a := by
    dsimp [a]
    apply (lt_div_iff₀ Real.pi_pos).2
    linarith [Complex.neg_pi_lt_arg z]
  have hhi : a ≤ 180000 := by
    dsimp [a]
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Complex.arg_le_pi z]
  rcases le_or_gt 0 a with h | h
  · exact ⟨a, h, by linarith, ha⟩
  · exact ⟨a + 360000, by linarith, by linarith, (polar_add_period _ _).trans ha⟩

theorem sepSq_comm (r s a : ℝ) : sepSq r s a = sepSq s r a := by
  unfold sepSq
  ring

theorem sepSq_neg (r s a : ℝ) : sepSq r s (-a) = sepSq r s a := by
  simp only [sepSq, neg_mul, neg_div, Real.cos_neg]

theorem sepSq_abs (r s a : ℝ) : sepSq r s |a| = sepSq r s a := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, sepSq_neg]

theorem sepSq_add_int_mul (r s a : ℝ) (k : ℤ) : sepSq r s (a + k * 360000) = sepSq r s a := by
  unfold sepSq
  rw [show (a + (k : ℝ) * 360000) * Real.pi / 180000 =
      a * Real.pi / 180000 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

theorem sepSq_add_period (r s a : ℝ) : sepSq r s (a + 360000) = sepSq r s a := by
  simpa using sepSq_add_int_mul r s a 1

theorem sepSq_complement (r s a : ℝ) : sepSq r s (360000 - a) = sepSq r s a := by
  rw [sub_eq_neg_add, sepSq_add_period, sepSq_neg]

theorem sepSq_mono {r s a b : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 180000) : sepSq r s a ≤ sepSq r s b := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ a * Real.pi / 180000 by positivity)
    (show b * Real.pi / 180000 ≤ Real.pi by nlinarith [mul_nonneg (sub_nonneg.mpr hb) Real.pi_pos.le])
    (show a * Real.pi / 180000 ≤ b * Real.pi / 180000 by gcongr)
  unfold sepSq
  linarith [mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * r * s by positivity)]

theorem sepSq_strict_mono {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 180000) : sepSq r s a < sepSq r s b := by
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ a * Real.pi / 180000 by positivity)
    (show b * Real.pi / 180000 ≤ Real.pi by nlinarith [mul_nonneg (sub_nonneg.mpr hb) Real.pi_pos.le])
    (show a * Real.pi / 180000 < b * Real.pi / 180000 by gcongr)
  unfold sepSq
  linarith [mul_lt_mul_of_pos_left hcos (show 0 < 2 * r * s by positivity)]

theorem gap_of_sepSq_le_one {r s d : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : d ≤ 180000) (h : sepSq r s d ≤ 1) : Gap r s d := by
  intro a ha hsep
  by_contra! had
  exact (not_lt_of_ge hsep) ((sepSq_strict_mono hr hs ha had hd).trans_le h)

theorem gap_of_sepSq_lt_one {r s d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : d ≤ 180000) (h : sepSq r s d < 1) : Gap r s d := by
  intro a ha hsep
  by_contra! had
  exact (not_lt_of_ge hsep) ((sepSq_mono hr hs ha had.le hd).trans_lt h)

theorem gap_comm {r s d : ℝ} : Gap r s d ↔ Gap s r d := by
  unfold Gap
  simp only [sepSq_comm s r]

theorem gap_mono {r s d e : ℝ} (h : Gap r s d) (he : e ≤ d) : Gap r s e := by
  intro a ha hsep
  exact he.trans (h a ha hsep)

theorem gap_of_sum_lt_one {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s < 1)
    (d : ℝ) : Gap r s d := by
  intro a _ hsep
  have hcos := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (a * Real.pi / 180000))
    (show 0 ≤ 2 * r * s by positivity)
  have hsquare : (r + s) ^ 2 < 1 ^ 2 := by
    exact (sq_lt_sq₀ (add_nonneg hr hs) (by norm_num)).mpr h
  unfold sepSq at hsep
  exfalso
  linarith [show (r + s) ^ 2 = r ^ 2 + s ^ 2 + 2 * r * s by ring]

private theorem sepSq_le_max_left {l u r : ℝ} (hl : l ≤ r) (hu : r ≤ u) (s a : ℝ) :
    sepSq r s a ≤ max (sepSq l s a) (sepSq u s a) := by
  let k := 2 * s * Real.cos (a * Real.pi / 180000)
  by_cases h : 0 ≤ u + r - k
  · apply le_max_of_le_right
    have hid : sepSq u s a - sepSq r s a = (u - r) * (u + r - k) := by
      dsimp [sepSq, k]
      ring
    rw [← sub_nonneg, hid]
    exact mul_nonneg (sub_nonneg.mpr hu) h
  · apply le_max_of_le_left
    have hid : sepSq l s a - sepSq r s a = (r - l) * (k - r - l) := by
      dsimp [sepSq, k]
      ring
    rw [← sub_nonneg, hid]
    exact mul_nonneg (sub_nonneg.mpr hl) (by linarith)

/-- Separate convexity bounds the distance squared by its largest corner value. -/
theorem sepSq_le_max_corners {l u v w r s : ℝ}
    (hl : l ≤ r) (hu : r ≤ u) (hv : v ≤ s) (hw : s ≤ w) (a : ℝ) :
    sepSq r s a ≤ max (max (sepSq l v a) (sepSq l w a)) (max (sepSq u v a) (sepSq u w a)) := by
  refine (sepSq_le_max_left hl hu s a).trans (max_le_max ?_ ?_)
  · simpa only [sepSq_comm l] using sepSq_le_max_left hv hw l a
  · simpa only [sepSq_comm u] using sepSq_le_max_left hv hw u a

/-- A directed Gap bound applies both ways around the circle. -/
theorem Gap.arc_bounds {r s d a : ℝ} (h : Gap r s d) (ha : |a| ≤ 360000)
    (hsep : 1 ≤ sepSq r s a) : d ≤ |a| ∧ d ≤ 360000 - |a| := by
  have hs : 1 ≤ sepSq r s |a| := by simpa only [sepSq_abs] using hsep
  exact ⟨h _ (abs_nonneg _) hs, h _ (sub_nonneg.mpr ha) (by simpa only [sepSq_complement] using hs)⟩

theorem Separated.one_le_sepSq {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) {a : Fin n → ℝ}
    (ha : ∀ i, polar ‖p i‖ (a i) = p i) {i j : Fin n} (hij : i ≠ j) :
    1 ≤ sepSq ‖p i‖ ‖p j‖ (a i - a j) := by
  rw [← norm_sub_polar_sq, ha, ha]
  have h := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 (hp i j hij)
  norm_num at h ⊢
  exact h

/-- Increasing the larger of two nonnegative radii only increases the distance. -/
theorem sepSq_mono_radius {r R s : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrR : r ≤ R) (a : ℝ) :
    sepSq r s a ≤ sepSq R s a := by
  have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (a * Real.pi / 180000))
    (show 0 ≤ 2 * s by positivity)
  have hid : sepSq R s a - sepSq r s a =
      (R - r) * (R + r - 2 * s * Real.cos (a * Real.pi / 180000)) := by
    unfold sepSq
    ring
  rw [← sub_nonneg, hid]
  exact mul_nonneg (sub_nonneg.mpr hrR) (by linarith)

theorem B_pos : 0 < B := by
  unfold B
  exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])))

theorem one_lt_B : 1 < B := by
  have hspos : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs : Real.sin (Real.pi / 18) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold B
  apply (lt_div_iff₀ (mul_pos (by norm_num) hspos)).mpr
  linarith

theorem C_pos : 0 < C := by
  unfold C
  have h : 1 / B < 1 := (div_lt_iff₀ B_pos).2 (by simpa using one_lt_B)
  linarith [one_lt_B]

theorem C_lt_B : C < B := by
  unfold C
  linarith [one_div_pos.mpr B_pos]

theorem sepSq_B_B_20000 : sepSq B B 20000 = 1 := by
  have hs : Real.sin (Real.pi / 18) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  unfold sepSq B
  rw [show (20000 : ℝ) * Real.pi / 180000 = 2 * (Real.pi / 18) by ring,
    Real.cos_two_mul_eq_one_sub]
  field_simp
  ring

theorem gap_B_B : Gap B B 20000 :=
  gap_of_sepSq_le_one B_pos B_pos (by norm_num) sepSq_B_B_20000.le

theorem angle_gt_20000_of_sepSq_B_B_gt_one {a : ℝ} (ha : 0 ≤ a)
    (hsep : 1 < sepSq B B a) : 20000 < a := by
  by_contra! h
  exact (not_lt_of_ge ((sepSq_mono B_pos.le B_pos.le ha h (by norm_num)).trans
    sepSq_B_B_20000.le)) hsep

/-- Pushing one outer point to radius `B` cannot decrease its separation from another
point. When both points start strictly inside `B`, the inequality is strict. -/
theorem sepSq_push_B {r s a : ℝ} (hrC : C ≤ r) (hrB : r ≤ B) (hs : 0 ≤ s) (hsB : s ≤ B)
    (hsep : 1 ≤ sepSq r s a) :
    sepSq r s a ≤ sepSq B s a ∧ (r < B → s < B → sepSq r s a < sepSq B s a) := by
  have hr : 0 < r := C_pos.trans_le hrC
  have hrB' : B ^ 2 - 1 ≤ B * r := by
    have h := mul_le_mul_of_nonneg_left hrC B_pos.le
    have heq : B * C = B ^ 2 - 1 := by
      unfold C
      field_simp [B_pos.ne']
    rwa [heq] at h
  have hid : r * (sepSq B s a - sepSq r s a) =
      (B - r) * ((sepSq r s a - 1) + (B * r - s ^ 2 + 1)) := by
    unfold sepSq
    ring
  constructor
  · apply (le_of_mul_le_mul_left ?_ hr)
    rw [← sub_nonneg, ← mul_sub, hid]
    have hsq : s ^ 2 ≤ B ^ 2 := (sq_le_sq₀ hs B_pos.le).mpr hsB
    exact mul_nonneg (sub_nonneg.mpr hrB) (by linarith)
  · intro hr' hs'
    apply (lt_of_mul_lt_mul_left ?_ hr.le)
    rw [← sub_pos, ← mul_sub, hid]
    have hsq : s ^ 2 < B ^ 2 := (sq_lt_sq₀ hs B_pos.le).mpr hs'
    exact mul_pos (sub_pos.mpr hr') (by linarith)

end

end Packing37
