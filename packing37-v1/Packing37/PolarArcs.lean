import Packing37.Polar

namespace Packing37

open scoped BigOperators

private theorem exists_arc_span_from {α : Type*} (S : Finset α) (a w : α → ℝ) :
    ∀ i ∈ S, (∀ j ∈ S, a i ≤ a j) →
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → a j ≤ a k → w j + w k ≤ a k - a j) →
      ∃ j ∈ S, a i ≤ a j ∧ 2 * (∑ k ∈ S, w k) ≤ a j - a i + w i + w j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i hi hmin hforward
    by_cases h : (S.erase i).Nonempty
    · obtain ⟨j, hj, hjmin⟩ := (S.erase i).exists_min_image a h
      obtain ⟨k, hk, hjk, hspan⟩ := ih (S.erase i) (Finset.erase_ssubset hi) j hj hjmin
        (fun u hu v hv => hforward u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv))
      have hjS := Finset.mem_of_mem_erase hj
      have hkS := Finset.mem_of_mem_erase hk
      have hij := hmin j hjS
      refine ⟨k, hkS, hij.trans hjk, ?_⟩
      have hstep := hforward i hi j hjS (Finset.ne_of_mem_erase hj).symm hij
      linarith [Finset.sum_erase_add S w hi]
    · have hs : S.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨i, hi, le_rfl, ?_⟩
      have hsum := Finset.sum_erase_add S w hi
      simp only [hs, Finset.sum_empty, zero_add] at hsum
      rw [← hsum]
      linarith

private theorem exists_arc_span {α : Type*} {S : Finset α} (hS : S.Nonempty) (a w : α → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i + w j ≤ |a i - a j|) :
    ∃ i ∈ S, ∃ j ∈ S, a i ≤ a j ∧ 2 * (∑ k ∈ S, w k) ≤ a j - a i + w i + w j := by
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image a hS
  refine ⟨i, hi, exists_arc_span_from S a w i hi hmin ?_⟩
  intro j hj k hk hjk hle
  simpa only [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] using hsep j hj k hk hjk

/-- Half-widths fitting between any two marked angles in both directions have total full
width at most a turn. The proof telescopes the gaps from the first angle to the last,
then includes the gap across the cut. -/
theorem arc_sum_le {α : Type*} (S : Finset α) (a w : α → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hself : ∀ i ∈ S, 2 * w i ≤ L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      w i + w j ≤ |a i - a j| ∧ w i + w j ≤ L - |a i - a j|) :
    2 * (∑ i ∈ S, w i) ≤ L := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨i, hi, j, hj, hle, hspan⟩ := exists_arc_span h a w (fun i hi j hj hne =>
      (hsep i hi j hj hne).1)
    by_cases hij : i = j
    · subst j
      linarith [hself i hi]
    · have hwrap := (hsep i hi j hj hij).2
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hwrap
      linarith
  · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hL

/-- A strictly available wrap gap (and slack for a single marked angle) gives strict
slack in the total arc budget. -/
theorem arc_sum_lt {α : Type*} (S : Finset α) (a w : α → ℝ) {L : ℝ} (hL : 0 < L)
    (hself : ∀ i ∈ S, 2 * w i < L)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      w i + w j ≤ |a i - a j| ∧ w i + w j < L - |a i - a j|) :
    2 * (∑ i ∈ S, w i) < L := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨i, hi, j, hj, hle, hspan⟩ := exists_arc_span h a w (fun i hi j hj hne =>
      (hsep i hi j hj hne).1)
    by_cases hij : i = j
    · subst j
      linarith [hself i hi]
    · have hwrap := (hsep i hi j hj hij).2
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hwrap
      linarith
  · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hL

end Packing37
