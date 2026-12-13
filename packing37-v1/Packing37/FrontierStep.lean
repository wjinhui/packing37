import Packing37.FrontierPrune
import Packing37.Recurrence

namespace Packing37

structure Table (n : Nat) where
  cost : Row n
  edge : Vector (Row n) n

@[inline] def Table.edgeFn (t : Table n) (j a : Fin n) : Int := (t.edge.get j).get a

namespace Frontier

variable {n : Nat}

@[inline] private def nextValue (start p mean base old : Int) : Int :=
  max (old + p) (start + base) - mean

/-- Compute the next row and its cutoff together, with one pass over the coordinates.
The cutoff is `max(start, max_k (old[k] + p - g[k]))`. -/
def next (g old : Row n) (start p mean : Int) : Row n × Int :=
  loop (Array.emptyWithCapacity n) start (by simp)
where
  loop (acc : Array Int) (cut : Int) (hacc : acc.size ≤ n) : Row n × Int :=
    if hi : acc.size < n then
      let i : Fin n := ⟨acc.size, hi⟩
      let base := g.get i
      let prior := old.get i
      let skip := prior + p
      let x := max skip (start + base) - mean
      loop (acc.push x) (max cut (skip - base)) (by simp; omega)
    else (⟨acc, by omega⟩, cut)
  termination_by n - acc.size
  decreasing_by simp; omega

private theorem next_loop_spec (g old : Row n) (start p mean : Int)
    (acc : Array Int) (cut : Int) (hacc : acc.size ≤ n) (hstart : start ≤ cut)
    (hprefix : ∀ i (hi : i < acc.size),
      acc[i] = nextValue start p mean g[i] old[i] ∧ acc[i] + mean ≤ cut + g[i])
    (a : Fin n) :
    let r := next.loop g old start p mean acc cut hacc
    r.1.get a = nextValue start p mean (g.get a) (old.get a) ∧
      r.1.get a + mean ≤ r.2 + g.get a := by
  dsimp only
  rw [next.loop]
  split
  · rename_i hi
    let base := g[acc.size]
    let skip := old[acc.size] + p
    let x := max skip (start + base) - mean
    let cut' := max cut (skip - base)
    have hcut : cut ≤ cut' := Int.le_max_left ..
    refine next_loop_spec g old start p mean (acc.push x) cut' _ (Int.le_trans hstart hcut) ?_ a
    intro k hk
    rw [Array.getElem_push]
    split
    · rename_i hk'
      obtain ⟨heq, hbound⟩ := hprefix k hk'
      exact ⟨heq, by omega⟩
    · have heq : k = acc.size := by simp at hk; omega
      subst k
      refine ⟨rfl, ?_⟩
      have hskip : skip - base ≤ cut' := Int.le_max_right ..
      have hm : max skip (start + base) ≤ cut' + base := Int.max_le.mpr ⟨by omega, by omega⟩
      change x + mean ≤ cut' + base
      dsimp only [x]
      omega
  · rename_i hn
    exact hprefix a.val (by have := a.isLt; omega)
termination_by n - acc.size
decreasing_by simp; omega

theorem next_spec (t : Table n) (j : Fin n) (old : Row n) (mean : Int) (a : Fin n) :
    let r := next (t.edge.get j) old (old.get j) (t.cost.get j) mean
    r.1.get a = step t.edgeFn t.cost.get mean j old.get a ∧
      r.1.get a + mean ≤ r.2 + t.edgeFn j a :=
  next_loop_spec _ _ _ _ _ _ _ _ (Int.le_refl _) (by simp) a

end Frontier
end Packing37
