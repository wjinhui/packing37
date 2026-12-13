import Packing37.Construction
import Packing37.DiskGeometry
import Packing37.LowerBound
import Packing37.Evaluations

namespace Packing37

open Fixed

theorem packing37_outer_card {p : Fin 37 → ℂ} (hp : Separated p) (hB : ∀ i, ‖p i‖ ≤ B) :
    (outerIndices p).card = 18 := packing37_outer_card_of_checks checksValid hp hB

/-- The set of radii admitting 37 unit-separated centers is exactly the interval `[B, ∞)`. -/
theorem centers37_iff (R : ℝ) :
    (∃ p : Fin 37 → ℂ, (∀ i, ‖p i‖ ≤ R) ∧ Separated p) ↔ B ≤ R := by
  constructor
  · rintro ⟨p, hR, hp⟩
    by_contra! h
    exact no_packing37_inside_B_of_checks checksValid hp (fun i => (hR i).trans_lt h)
  · intro h
    obtain ⟨p, hB, hp⟩ := exists_packing_at_B
    exact ⟨p, fun i => (hB i).trans h, hp⟩

/-- Geometric encoding of 37 closed unit disks whose interiors are pairwise disjoint.
A unit disk centered at `p i` fits precisely when `‖p i‖ + 1 ≤ R`. -/
def UnitDisksFit (R : ℝ) : Prop :=
  ∃ p : Fin 37 → ℂ, (∀ i, ‖p i‖ + 1 ≤ R) ∧ ∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖

theorem unit_disks37_iff (R : ℝ) :
    UnitDisksFit R ↔ 1 + (Real.sin (Real.pi / 18))⁻¹ ≤ R := by
  have hsin : 0 < Real.sin (Real.pi / 18) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hB : 2 * B = (Real.sin (Real.pi / 18))⁻¹ := by
    unfold B
    field_simp [hsin.ne']
  have hscale (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ = |a| * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · rintro ⟨p, hR, hp⟩
    let q (i : Fin 37) : ℂ := ((1 / 2 : ℝ) : ℂ) * p i
    have hqR (i) : ‖q i‖ ≤ (R - 1) / 2 := by
      simp only [q, hscale]
      have h := hR i
      norm_num
      linarith
    have hq : Separated q := by
      intro i j hij
      unfold q
      rw [← mul_sub, hscale]
      have h := hp i j hij
      norm_num
      linarith
    have h := (centers37_iff _).1 ⟨q, hqR, hq⟩
    linarith
  · intro h
    obtain ⟨p, hpR, hp⟩ := exists_packing_at_B
    let q (i : Fin 37) : ℂ := ((2 : ℝ) : ℂ) * p i
    refine ⟨q, ?_, ?_⟩
    · intro i
      simp only [q, hscale]
      norm_num
      linarith [hpR i]
    · intro i j hij
      unfold q
      rw [← mul_sub, hscale]
      norm_num
      linarith [hp i j hij]

/-- Closed unit disks contained in the same closed disk, with pairwise disjoint interiors. -/
theorem closed_unit_disks37_iff (R : ℝ) :
    (∃ p : Fin 37 → ℂ, (∀ i, Metric.closedBall (p i) 1 ⊆ Metric.closedBall 0 R) ∧
      (∀ i j, i ≠ j → Disjoint (Metric.ball (p i) 1) (Metric.ball (p j) 1))) ↔
      1 + (Real.sin (Real.pi / 18))⁻¹ ≤ R := by
  simpa only [UnitDisksFit, unit_closedBall_subset_iff, unit_balls_disjoint_iff] using unit_disks37_iff R

end Packing37
