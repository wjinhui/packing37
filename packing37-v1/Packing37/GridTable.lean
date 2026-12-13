import Packing37.GridTableCore
import Packing37.Grid
import Packing37.FrontierStep

namespace Packing37.Fixed

private lemma gapPoint_comm (x y : ℕ) : gapPoint x y = gapPoint y x := by
  have h : 2 * (x : ℤ) * y = 2 * (y : ℤ) * x := by ring
  simp only [gapPoint, Nat.add_comm x y, Bool.or_comm (decide (x ≥ y + one)),
    add_comm (sq x) (sq y), h]

private lemma gapBand_comm (x y : Band) : gapBand x y = gapBand y x := by
  simp only [gapBand]
  rw [gapPoint_comm y.lo x.lo, gapPoint_comm y.lo x.hi, gapPoint_comm y.hi x.lo,
    gapPoint_comm y.hi x.hi]
  ac_rfl

private lemma le_foldl_iff {α : Type} (f : ℕ → α → ℕ) (w : α → ℕ → Prop) (k : ℕ)
    (h : ∀ m x, k ≤ f m x ↔ k ≤ m ∧ w x k) (xs : List α) (init : ℕ) :
    k ≤ xs.foldl f init ↔ k ≤ init ∧ ∀ x ∈ xs, w x k := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, h]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

private lemma le_bandEdge (k : ℕ) (a b : Band) (price bonus : ℕ) :
    k ≤ bandEdge a b price bonus ↔
      k ≤ 2 * turn ∧ ∀ u ∈ pieces a, ∀ v ∈ pieces b, k ≤ weightedGap u v price bonus := by
  unfold bandEdge
  refine le_foldl_iff _ (fun u k => ∀ v ∈ pieces b, k ≤ weightedGap u v price bonus) _
    (fun m u => ?_) _ _
  exact le_foldl_iff _ (fun v k => k ≤ weightedGap u v price bonus) _ (fun _ _ => le_min_iff) _ _

private lemma vec_ofFn {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn i.isLt

private lemma bandEdge_comm (a b : Band) (price bonus : ℕ) :
    bandEdge a b price bonus = bandEdge b a price bonus := by
  have hgap (u v : Band) : weightedGap u v price bonus = weightedGap v u price bonus := by
    simp only [weightedGap]
    rw [gapBand_comm u v, Nat.add_comm (pieceFee u price bonus)]
  have h k : k ≤ bandEdge a b price bonus ↔ k ≤ bandEdge b a price bonus := by
    rw [le_bandEdge, le_bandEdge]
    constructor <;> rintro ⟨hk, h⟩ <;> exact ⟨hk, fun u hu v hv => (hgap v u) ▸ h v hv u hu⟩
  exact Nat.le_antisymm ((h _).1 le_rfl) ((h _).2 le_rfl)

@[simp] lemma gridTable_cost (bands : Vector Band n) (price bonus : ℕ) (i : Fin n) :
    (gridTable bands price bonus).cost.get i = (bandCost (bands.get i) price bonus : ℤ) := by
  simp [gridTable, vec_ofFn]

@[simp] lemma gridTable_edge (bands : Vector Band n) (price bonus : ℕ) (i j : Fin n) :
    (gridTable bands price bonus).edgeFn i j = (bandEdge (bands.get i) (bands.get j) price bonus : ℤ) := by
  simp only [gridTable, Table.edgeFn, vec_ofFn]
  split
  · simp
  · rename_i h
    have h' : j ≤ i := le_of_lt (not_le.mp h)
    simp [h', bandEdge_comm (bands.get j) (bands.get i)]

lemma gridTable_symmetric (bands : Vector Band n) (price bonus : ℕ) (i j : Fin n) :
    (gridTable bands price bonus).edgeFn i j = (gridTable bands price bonus).edgeFn j i := by
  simp only [gridTable_edge, bandEdge_comm (bands.get i) (bands.get j)]

@[simp] lemma seamTable_cost (t : Table n) (e : Fin n) (active : Fin n → Bool)
    (u : Vector ℤ n) (lo hi : ℤ) : (seamTable t e active u lo hi).cost = t.cost := rfl

lemma seamTable_edge (t : Table n) (e i j : Fin n) (active : Fin n → Bool)
    (u : Vector ℤ n) (lo hi : ℤ) :
    (seamTable t e active u lo hi).edgeFn i j =
      if i = e ∧ j ≠ e ∧ active j = true then max (t.edgeFn i j) (u.get j + t.cost.get j / 2 + lo)
      else if j = e ∧ i ≠ e ∧ active i = true then max (t.edgeFn i j) (u.get i + t.cost.get i / 2 - hi)
      else t.edgeFn i j := by
  simp [seamTable, Table.edgeFn, vec_ofFn]

lemma range_of_widthsOK {bands : Vector Band n} {active : Fin n → Bool} {u : Vector ℤ n} {cap : ℕ}
    (h : widthsOK bands active u cap = true) {i : Fin n} (hi : active i = true) :
    0 ≤ u.get i ∧ u.get i ≤ (cap : ℤ) := by
  simp only [widthsOK, Bool.and_eq_true] at h
  have hh := h.1
  rw [Array.all_eq_true] at hh
  have hi' : i.val < (Array.finRange n).size := by simp
  simpa [hi] using hh i.val hi'

lemma gap_of_widthsOK {bands : Vector Band n} {active : Fin n → Bool} {u : Vector ℤ n} {cap : ℕ}
    (h : widthsOK bands active u cap = true) {i j : Fin n}
    (hi : active i = true) (hj : active j = true) :
    u.get i + u.get j ≤ (gapBand (bands.get i) (bands.get j) : ℤ) := by
  simp only [widthsOK, Bool.and_eq_true] at h
  have hh := h.2
  simp only [Array.all_eq_true] at hh
  have hi' : i.val < (Array.finRange n).size := by simp
  have hj' : j.val < (Array.finRange n).size := by simp
  simpa [hi, hj] using hh i.val hi' j.val hj'

end Packing37.Fixed
