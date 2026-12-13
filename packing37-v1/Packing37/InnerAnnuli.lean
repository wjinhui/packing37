import Packing37.Grid
import Packing37.Outer

namespace Packing37.Fixed

open scoped BigOperators

private theorem abs_angle_diff_le {a b : ℝ} (ha : 0 ≤ a ∧ a < 360000)
    (hb : 0 ≤ b ∧ b < 360000) : |a - b| ≤ 360000 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private def lowAnnulus : Band := ⟨850000, low⟩

private theorem low_corner {x y : ℕ}
    (h : (sq x + sq y - sq one) * scale ≤ 2 * (x : ℤ) * y * cosFloor 51429) :
    sepSq (radius x) (radius y) 51429 ≤ 1 := by
  have hcos := (div_le_iff₀ (by norm_num [scale] : 0 < (scale : ℝ))).mp (cosFloor_sound 51429)
  have htest : ((x : ℝ) * x + (y : ℝ) * y - (one : ℝ) * one) * (scale : ℝ) ≤
      2 * (x : ℝ) * y * (cosFloor 51429 : ℝ) := by
    unfold sq at h
    exact_mod_cast h
  have hb := htest.trans (mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2 * (x : ℝ) * y))
  norm_num [scale, one] at hb
  unfold sepSq radius
  linarith only [hb]

-- Check the four corners at the one required angle, not four full bisections.
private theorem low_gap {r s : ℝ} (hr : lowAnnulus.Contains r) (hs : lowAnnulus.Contains s) :
    Gap r s 51429 := by
  have hpos : 0 < radius lowAnnulus.lo := by norm_num [radius, lowAnnulus]
  apply gap_of_sepSq_le_one (hpos.trans_le hr.1) (hpos.trans_le hs.1) (by norm_num)
  refine (sepSq_le_max_corners hr.1 hr.2 hs.1 hs.2 51429).trans ?_
  exact max_le (max_le (low_corner (by decide)) (low_corner (by decide)))
    (max_le (low_corner (by decide)) (low_corner (by decide)))

/-- Seven points would consume more than one turn in the lower annulus. -/
theorem low_annulus_card_le {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, (Band.mk 850000 low).Contains ‖p i‖) : S.card ≤ 6 := by
  obtain ⟨a, ha, hpolar⟩ := exists_polar_angles p
  have hgap (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) : Gap ‖p i‖ ‖p j‖ 51429 :=
    low_gap (hS i hi) (hS j hj)
  have h := arc_sum_le S a (fun _ => 51429 / 2) (L := 360000) (by norm_num) (by norm_num)
    (fun i hi j hj hij => by
      have hs := (hgap i j hi hj).arc_bounds (abs_angle_diff_le (ha i) (ha j))
        (hp.one_le_sepSq hpolar hij)
      constructor <;> linarith [hs.1, hs.2])
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hreal : (S.card : ℝ) < 7 := by linarith
  have hnat : S.card < 7 := by exact_mod_cast hreal
  omega

/-- The pairwise weighted angular lower bound to certify on the upper-annulus grid. -/
def UpperAnnulusBound : Prop :=
  ∀ r s, (Band.mk high cap).Contains r → (Band.mk high cap).Contains s →
    ∀ a : ℝ, 0 ≤ a → 1 ≤ sepSq r s a → 29409 ≤ a + (fee 22300 0 r + fee 22300 0 s) / 2

/-- The certified weighted gap cannot fit an upper annulus of at least 13 points with
its available tariff budget. -/
theorem upper_annulus_false {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) (hg : UpperAnnulusBound)
    (S : Finset (Fin n)) (hsize : 13 ≤ S.card)
    (hS : ∀ i ∈ S, (Band.mk high cap).Contains ‖p i‖)
    (hbudget : ∑ i ∈ S, tariff ‖p i‖ ≤ (S.card : ℝ) - 12) : False := by
  obtain ⟨a, ha, hpolar⟩ := exists_polar_angles p
  let q (i : Fin n) := fee 22300 0 ‖p i‖
  let w (i : Fin n) : ℝ := (29409 - q i) / 2
  have hq (i : Fin n) : q i = 22300 * tariff ‖p i‖ := by simp [q, fee, centralFee]
  have h := arc_sum_le S a w (L := 360000) (by norm_num)
    (fun i _ => by
      dsimp only [w]
      rw [hq]
      linarith [tariff_nonneg ‖p i‖])
    (fun i hi j hj hij => by
      have hs := hp.one_le_sepSq hpolar hij
      have habs : 1 ≤ sepSq ‖p i‖ ‖p j‖ |a i - a j| := by simpa only [sepSq_abs] using hs
      have hwrap : 1 ≤ sepSq ‖p i‖ ‖p j‖ (360000 - |a i - a j|) := by
        simpa only [sepSq_complement] using habs
      have h₁ := hg _ _ (hS i hi) (hS j hj) _ (abs_nonneg _) habs
      have h₂ := hg _ _ (hS i hi) (hS j hj) _ (sub_nonneg.mpr (abs_angle_diff_le (ha i) (ha j))) hwrap
      exact ⟨by dsimp only [w, q]; linarith, by dsimp only [w, q]; linarith⟩)
  have hsum : 2 * (∑ i ∈ S, w i) =
      29409 * (S.card : ℝ) - 22300 * (∑ i ∈ S, tariff ‖p i‖) := by
    simp only [w, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hq, ← Finset.mul_sum]
    ring
  rw [hsum] at h
  have hsize' : (13 : ℝ) ≤ S.card := by exact_mod_cast hsize
  linarith

end Packing37.Fixed
