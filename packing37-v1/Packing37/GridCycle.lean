import Packing37.Checks
import Packing37.Seam

namespace Packing37.Fixed

open AngleCycle

lemma grid_bounds {N m : ℕ} {c : AngleCycle (Fin N) m} (bands : Vector Band N)
    (price bonus : ℕ) (r : Fin (m + 1) → ℝ) (hv : ∀ i, (bands.get i).Valid)
    (hr : ∀ i, (bands.get (c.letter i)).Contains (r i)) (hcp : ∀ i, r i ≤ radius cap)
    (hf : ∀ i, fee price bonus (r i) = c.fee i)
    (hsep : ∀ ⦃i j⦄, i < j → 1 ≤ sepSq (r i) (r j) (c.angle j - c.angle i)) :
    c.PairBounds (gridTable bands price bonus).edgeFn ∧
      c.LapBounds (gridTable bands price bonus).edgeFn ∧
      c.CostBounds (gridTable bands price bonus).cost.get := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hforward : 0 ≤ c.angle j - c.angle i := sub_nonneg.mpr (c.angle_mono hij.le)
    have hback : 0 ≤ Packing37.turn + c.angle i - c.angle j := by
      have h₁ := c.angle_le_turn j
      have h₂ := c.angle_nonneg i
      linarith
    have hback' : 1 ≤ sepSq (r j) (r i) (Packing37.turn + c.angle i - c.angle j) := by
      rw [show Packing37.turn + c.angle i - c.angle j = 360000 - (c.angle j - c.angle i) by
        unfold Packing37.turn; ring, sepSq_complement, sepSq_comm]
      exact hsep hij
    constructor <;> rw [gridTable_edge, Int.cast_natCast, ← hf i, ← hf j]
    · exact bandEdge_sound (hv _) (hv _) (hr i) (hr j) (hcp i) (hcp j) price bonus
        hforward (.inl (hsep hij))
    · rw [add_comm (fee price bonus (r i))]
      exact bandEdge_sound (hv _) (hv _) (hr j) (hr i) (hcp j) (hcp i) price bonus hback (.inl hback')
  · intro i
    rw [gridTable_edge, Int.cast_natCast, ← hf i]
    have h := bandEdge_sound (hv _) (hv _) (hr i) (hr i) (hcp i) (hcp i) price bonus
      (angle := 360000) (by norm_num) (Or.inr le_rfl)
    unfold Packing37.turn
    linarith
  · intro i
    rw [gridTable_cost, Int.cast_natCast, ← hf i]
    exact bandCost_sound (hv _) (hr i) (hcp i) price bonus

private lemma seam_edges_eq (a : AnchorCase) (o : ℕ × ℕ) :
    (a.table o).edgeFn = AngleCycle.seamEdges a.baseTable.edgeFn a.baseTable.cost.get
      a.endpoint (fun i => a.active i = true) a.widths.get o.1 o.2 := by
  funext i j
  simp only [AnchorCase.table, seamTable_edge, AngleCycle.seamEdges]

theorem anchor_check_gt_budget {m : ℕ} (a : AnchorCase) (ha : a.check = true) (ht : a.tests = true)
    (c : AngleCycle (Fin (a.grid.length + 1)) m) (r : Fin (m + 1) → ℝ)
    (hm : m = 18 ∨ m = 19) (he : c.letter 0 = a.endpoint)
    (hletters : ∀ i, 0 < i → c.letter i ∈ a.letters)
    (hordinary : ∀ i, 0 < i → c.letter i ≠ a.endpoint)
    (hv : ∀ i, (a.bands.get i).Valid) (hr : ∀ i, (a.bands.get (c.letter i)).Contains (r i))
    (hcp : ∀ i, r i ≤ radius cap) (hf : ∀ i, fee a.price 0 (r i) = c.fee i)
    (hsep : ∀ ⦃i j⦄, i < j → 1 ≤ sepSq (r i) (r j) (c.angle j - c.angle i)) :
    (360000 : ℝ) + (m - 17 : ℝ) * a.price < c.total := by
  let sel := fun i => a.active i = true
  obtain ⟨hpair, _, hfee⟩ := grid_bounds a.bands a.price 0 r hv hr hcp hf hsep
  have hwidths : widthsOK a.bands a.active a.widths a.maxOffset = true := by
    simp only [AnchorCase.tests, Bool.and_eq_true] at ht
    exact ht.1
  have htest (o : ℕ × ℕ) (ho : o ∈ a.offsets) :
      Search.anchorCheckPair (a.table o) a.letters (probes a.bands a.letters) a.endpoint
        18 (turn + a.price) (turn + 2 * a.price) = true := by
    simp only [AnchorCase.tests, Bool.and_eq_true, List.all_eq_true] at ht
    exact ht.2 o ho
  have hdiag : ∀ ⦃i⦄, 0 < i → sel (c.letter i) →
      2 * (a.widths.get (c.letter i) : ℝ) ≤ Packing37.turn := by
    intro i _ hi
    have hu : a.widths.get (c.letter i) + a.widths.get (c.letter i) ≤ (turn : ℤ) := by
      refine (gap_of_widthsOK hwidths hi hi).trans ?_
      exact_mod_cast gapBand_le_turn (a.bands.get (c.letter i)) (a.bands.get (c.letter i))
    have hu' : ((a.widths.get (c.letter i) + a.widths.get (c.letter i) : ℤ) : ℝ) ≤
        (turn : ℝ) := by exact_mod_cast hu
    simpa [turn, Packing37.turn, two_mul] using hu'
  have hcross : c.SeamCross sel a.widths.get := by
    apply seamCross_of_directions hdiag
    intro i j _ hij hi hj
    have hd := gap_of_widthsOK hwidths hi hj
    have hd' : ((a.widths.get (c.letter i) + a.widths.get (c.letter j) : ℤ) : ℝ) ≤
        (gapBand (a.bands.get (c.letter i)) (a.bands.get (c.letter j)) : ℝ) := by exact_mod_cast hd
    have hback : 0 ≤ Packing37.turn + c.angle i - c.angle j := by
      linarith [c.angle_le_turn j, c.angle_nonneg i]
    have hb : 1 ≤ sepSq (r i) (r j) (Packing37.turn + c.angle i - c.angle j) := by
      rw [show Packing37.turn + c.angle i - c.angle j = 360000 - (c.angle j - c.angle i) by
        unfold Packing37.turn; ring, sepSq_complement]
      exact hsep hij
    push_cast at hd'
    exact hd'.trans (gapBand_sound (hv _) (hv _) (hr i) (hr j) _ hback hb)
  obtain ⟨d, hd, z, hz₀, hzU, hseam⟩ := c.exists_seam_orientation sel a.widths.get
    (show (0 : ℝ) ≤ a.maxOffset by positivity) (fun _ _ hi => by
      exact_mod_cast (range_of_widthsOK hwidths hi).2) hcross
  obtain ⟨o, ho, hlo, hhi⟩ := a.cover_offset ha hz₀ hzU
  have hsym (i j) : a.baseTable.edgeFn i j = a.baseTable.edgeFn j i := gridTable_symmetric ..
  have hbase : d.PairBounds a.baseTable.edgeFn := by
    rcases hd with rfl | rfl
    · exact hpair
    · exact hpair.reflect hsym
  have hcost : d.CostBounds a.baseTable.cost.get := by
    rcases hd with rfl | rfl
    · exact hfee
    · exact hfee.reflect
  have h₀ : d.letter 0 = a.endpoint := by rcases hd with rfl | rfl <;> simpa using he
  have hmem : ∀ i, 0 < i → d.letter i ∈ a.letters := by
    intro i hi
    rcases hd with rfl | rfl
    · exact hletters i hi
    · cases i using Fin.cases with
      | zero => exact (lt_irrefl _ hi).elim
      | succ j => simpa using hletters j.rev.succ (Fin.succ_pos _)
  have hne : ∀ ⦃i⦄, 0 < i → d.letter i ≠ d.letter 0 := by
    intro i hi
    rw [h₀]
    rcases hd with rfl | rfl
    · exact hordinary i hi
    · cases i using Fin.cases with
      | zero => exact (lt_irrefl _ hi).elim
      | succ j => simpa using hordinary j.rev.succ (Fin.succ_pos _)
  have hh := hbase.anchor.seamEdges hcost hne hseam (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  rw [h₀, ← seam_edges_eq a o] at hh
  have htot : d.total = c.total := by rcases hd with rfl | rfl <;> simp
  have hT := Search.anchorCheckPair_eq (a.table o) a.letters (probes a.bands a.letters) a.endpoint
    18 (turn + a.price) (turn + 2 * a.price)
  have hc : Search.anchorCheck (a.table o) a.letters (probes a.bands a.letters) a.endpoint m
      ((turn : ℤ) + (m - 17 : ℤ) * a.price) = true := by
    have h := htest o ho
    rw [hT, Bool.and_eq_true] at h
    rcases hm with rfl | rfl
    · simpa using h.1
    · simpa using h.2
  have result := Search.anchor_gt_budget (a.table o) a.letters (probes a.bands a.letters)
    a.endpoint _ d hc h₀ hmem hh hcost
  simpa [htot, turn, Int.cast_add, Int.cast_sub, Int.cast_mul] using result

end Packing37.Fixed
