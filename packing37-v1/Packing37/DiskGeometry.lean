module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

namespace Packing37

/-- A closed disk of nonnegative radius fits inside a second closed disk exactly when
    the center distance plus the inner radius is at most the outer radius. -/
theorem closedBall_subset_closedBall_iff_dist (p c : ℂ) {r R : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall p r ⊆ Metric.closedBall c R ↔ dist p c + r ≤ R := by
  refine ⟨fun h => ?_, fun h => Metric.closedBall_subset_closedBall' (by simpa [add_comm] using h)⟩
  by_cases hp : p = c
  · subst c
    have hx : dist (p + (r : ℂ)) p = r := by
      simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hr]
    have hm := Metric.mem_closedBall.mp (h (Metric.mem_closedBall.mpr hx.le))
    simpa only [hx, dist_self, zero_add] using hm
  · let v : ℂ := p - c
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    let t : ℝ := r / ‖v‖
    have ht : 0 ≤ t := div_nonneg hr hv.le
    have ht' : t * ‖v‖ = r := div_mul_cancel₀ _ hv.ne'
    -- Continue the ray from the container center through the inner center.
    let x : ℂ := p + t • v
    have hxp : dist x p = r := by
      rw [dist_eq_norm, show x - p = t • v by simp [x], norm_smul_of_nonneg ht, ht']
    have hxc : dist x c = dist p c + r := by
      have he : x - c = (1 + t) • v := by
        rw [add_smul, one_smul]
        exact add_sub_right_comm p (t • v) c
      rw [dist_eq_norm, dist_eq_norm, he, norm_smul_of_nonneg (add_nonneg zero_le_one ht),
        add_mul, one_mul, ht']
    simpa only [hxc] using Metric.mem_closedBall.mp (h (Metric.mem_closedBall.mpr hxp.le))

theorem unit_closedBall_subset_iff (p : ℂ) (R : ℝ) :
    Metric.closedBall p 1 ⊆ Metric.closedBall 0 R ↔ ‖p‖ + 1 ≤ R := by
  simpa only [dist_eq_norm, sub_zero] using
    closedBall_subset_closedBall_iff_dist p 0 (R := R) zero_le_one

theorem unit_balls_disjoint_iff (p q : ℂ) :
    Disjoint (Metric.ball p 1) (Metric.ball q 1) ↔ 2 ≤ ‖p - q‖ := by
  simpa only [one_add_one_eq_two, dist_eq_norm] using
    disjoint_ball_ball_iff (x := p) (y := q) zero_lt_one zero_lt_one

end Packing37
