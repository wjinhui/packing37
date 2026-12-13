import Packing37.PolarArcs

namespace Packing37

open scoped BigOperators

noncomputable section

def outerIndices {n : ℕ} (p : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun i => C ≤ ‖p i‖

def innerIndices {n : ℕ} (p : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ‖p i‖ < C

@[simp] theorem mem_outerIndices {n : ℕ} {p : Fin n → ℂ} {i : Fin n} :
    i ∈ outerIndices p ↔ C ≤ ‖p i‖ := by simp [outerIndices]

@[simp] theorem mem_innerIndices {n : ℕ} {p : Fin n → ℂ} {i : Fin n} :
    i ∈ innerIndices p ↔ ‖p i‖ < C := by simp [innerIndices]

theorem outer_card_add_inner_card {n : ℕ} (p : Fin n → ℂ) :
    (outerIndices p).card + (innerIndices p).card = n := by
  simpa [outerIndices, innerIndices, not_le] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (C ≤ ‖p ·‖)

/-- The new radius after projecting the outer shell, leaving inner points fixed. -/
def projectRadius (r : ℝ) : ℝ := if C ≤ r then B else r

private theorem sepSq_push_right_B {r s a : ℝ} (hr : 0 ≤ r) (hrB : r ≤ B)
    (hsC : C ≤ s) (hsB : s ≤ B) (hsep : 1 ≤ sepSq r s a) :
    sepSq r s a ≤ sepSq r B a := by
  rw [sepSq_comm r s] at hsep ⊢
  rw [sepSq_comm r B]
  exact (sepSq_push_B hsC hsB hr hrB hsep).1

/-- Projection preserves (or increases) the distance of an already separated pair. -/
theorem sepSq_projectRadius {r s a : ℝ} (hr : 0 ≤ r) (hrB : r ≤ B) (hs : 0 ≤ s)
    (hsB : s ≤ B) (hsep : 1 ≤ sepSq r s a) :
    sepSq r s a ≤ sepSq (projectRadius r) (projectRadius s) a := by
  by_cases hrC : C ≤ r <;> by_cases hsC : C ≤ s
  · have h := (sepSq_push_B hrC hrB hs hsB hsep).1
    have h' := sepSq_push_right_B B_pos.le le_rfl hsC hsB (hsep.trans h)
    simpa [projectRadius, hrC, hsC] using h.trans h'
  · simpa [projectRadius, hrC, hsC] using (sepSq_push_B hrC hrB hs hsB hsep).1
  · simpa [projectRadius, hrC, hsC] using sepSq_push_right_B hr hrB hsC hsB hsep
  · simp [projectRadius, hrC, hsC]

/-- Two outer points strictly inside the disk move strictly farther apart. -/
theorem sepSq_push_both_B_of_lt {r s a : ℝ} (hrC : C ≤ r) (hrB : r < B) (hsC : C ≤ s)
    (hsB : s < B) (hsep : 1 ≤ sepSq r s a) : sepSq r s a < sepSq B B a := by
  have h := (sepSq_push_B hrC hrB.le (C_pos.le.trans hsC) hsB.le hsep).2 hrB hsB
  exact h.trans_le (sepSq_push_right_B B_pos.le le_rfl hsC hsB.le (hsep.trans h.le))

theorem exists_polar_angles {n : ℕ} (p : Fin n → ℂ) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i ∧ a i < 360000) ∧ (∀ i, polar ‖p i‖ (a i) = p i) := by
  choose a hlo hhi hpolar using fun i => exists_polar (p i)
  exact ⟨a, fun i => ⟨hlo i, hhi i⟩, hpolar⟩

private theorem abs_angle_sub_le {a b : ℝ} (ha : 0 ≤ a ∧ a < 360000)
    (hb : 0 ≤ b ∧ b < 360000) : |a - b| ≤ 360000 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- A tariff bounded by the mixed outer/inner gaps and the gaps of charged inner pairs
fits into the angular budget left by projecting the outer shell. -/
theorem inner_charge_budget {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (hB : ∀ i, ‖p i‖ ≤ B) (f : ℝ → ℝ)
    (hf : ∀ r, 0 ≤ r → r < C → 0 ≤ f r ∧ f r ≤ 1)
    (hcross : ∀ r, 0 ≤ r → r < C → 0 < f r → Gap B r (10000 * (1 + f r)))
    (hinner : ∀ r s, 0 ≤ r → r < C → 0 ≤ s → s < C → 0 < f r → 0 < f s → Gap r s 20000) :
    ∑ i ∈ innerIndices p, f ‖p i‖ ≤ 18 - ((outerIndices p).card : ℝ) := by
  classical
  obtain ⟨a, ha, hpolar⟩ := exists_polar_angles p
  let w (i : Fin n) : ℝ := 10000 * (if C ≤ ‖p i‖ then 1 else f ‖p i‖)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < w i)
  have hw (i : Fin n) : 0 ≤ w i ∧ w i ≤ 10000 := by
    by_cases hi : C ≤ ‖p i‖
    · norm_num [w, hi]
    · obtain ⟨h0, h1⟩ := hf _ (norm_nonneg _) (lt_of_not_ge hi)
      simp only [w, hi, ite_false]
      constructor <;> linarith
  have hpos (i : Fin n) (hi : i ∈ S) (hC : ¬ C ≤ ‖p i‖) : 0 < f ‖p i‖ := by
    have h := (Finset.mem_filter.mp hi).2
    simpa only [w, hC, ite_false, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 10000)] using h
  have hgap (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) :
      Gap (projectRadius ‖p i‖) (projectRadius ‖p j‖) (w i + w j) := by
    by_cases hCi : C ≤ ‖p i‖ <;> by_cases hCj : C ≤ ‖p j‖
    · norm_num [projectRadius, w, hCi, hCj, gap_B_B]
    · rw [show w i + w j = 10000 * (1 + f ‖p j‖) by simp [w, hCi, hCj]; ring]
      simpa [projectRadius, hCi, hCj] using
        hcross _ (norm_nonneg _) (lt_of_not_ge hCj) (hpos j hj hCj)
    · rw [show w i + w j = 10000 * (1 + f ‖p i‖) by simp [w, hCi, hCj]; ring]
      apply gap_comm.mp
      simpa [projectRadius, hCi, hCj] using
        hcross _ (norm_nonneg _) (lt_of_not_ge hCi) (hpos i hi hCi)
    · apply gap_mono _ (by linarith [(hw i).2, (hw j).2] : w i + w j ≤ 20000)
      simpa [projectRadius, hCi, hCj] using
        hinner _ _ (norm_nonneg _) (lt_of_not_ge hCi) (norm_nonneg _) (lt_of_not_ge hCj)
          (hpos i hi hCi) (hpos j hj hCj)
  have hbudget := arc_sum_le S a w (L := 360000) (by norm_num)
    (fun i _ => by linarith [(hw i).2]) (fun i hi j hj hij => by
      have h0 := hp.one_le_sepSq hpolar hij
      have hsep := h0.trans (sepSq_projectRadius (norm_nonneg _) (hB i) (norm_nonneg _) (hB j) h0)
      exact (hgap i j hi hj).arc_bounds (abs_angle_sub_le (ha i) (ha j)) hsep)
  have hfilter : ∑ i ∈ S, w i = ∑ i : Fin n, w i :=
    Finset.sum_filter_of_ne (p := fun i => 0 < w i) (fun i _ hi => lt_of_le_of_ne (hw i).1 hi.symm)
  rw [hfilter] at hbudget
  have hweights : ∑ i : Fin n, w i =
      10000 * (((outerIndices p).card : ℝ) + ∑ i ∈ innerIndices p, f ‖p i‖) := by
    simp only [w, ← Finset.mul_sum, Finset.sum_ite]
    simp [outerIndices, innerIndices, not_le]
  rw [hweights] at hbudget
  linarith

theorem outer_card_le {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) (hB : ∀ i, ‖p i‖ ≤ B) :
    (outerIndices p).card ≤ 18 := by
  have h := inner_charge_budget hp hB (fun _ => 0) (by simp) (by simp) (by simp)
  simp only [Finset.sum_const_zero] at h
  exact_mod_cast (show ((outerIndices p).card : ℝ) ≤ 18 by linarith)

theorem outer_card_le_of_strict {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (hB : ∀ i, ‖p i‖ < B) : (outerIndices p).card ≤ 17 := by
  classical
  obtain ⟨a, ha, hpolar⟩ := exists_polar_angles p
  have h := arc_sum_lt (outerIndices p) a (fun _ => 10000) (L := 360000) (by norm_num)
    (by norm_num) (fun i hi j hj hij => by
      have hsep := (hp.one_le_sepSq hpolar hij).trans_lt (sepSq_push_both_B_of_lt
        (mem_outerIndices.mp hi) (hB i) (mem_outerIndices.mp hj) (hB j) (hp.one_le_sepSq hpolar hij))
      have habs : 1 < sepSq B B |a i - a j| := by simpa only [sepSq_abs] using hsep
      have hwrap : 1 < sepSq B B (360000 - |a i - a j|) := by
        simpa only [sepSq_complement] using habs
      have h₁ := angle_gt_20000_of_sepSq_B_B_gt_one (abs_nonneg _) habs
      have h₂ := angle_gt_20000_of_sepSq_B_B_gt_one (sub_nonneg.mpr (abs_angle_sub_le (ha i) (ha j))) hwrap
      exact ⟨by linarith, by linarith⟩)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hreal : ((outerIndices p).card : ℝ) < 18 := by linarith
  have hnat : (outerIndices p).card < 18 := by exact_mod_cast hreal
  omega

end

end Packing37
