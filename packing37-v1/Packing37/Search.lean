import Packing37.SearchCore
import Packing37.Timeline

namespace Packing37.Search

variable {n : Nat}

theorem iterate_covers (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (depth : Nat) {initial : Frontier n} {init : Fin n → Int} {word : Nat → Fin n}
    (hinit : Covers initial init)
    (hletters : ∀ i, 1 ≤ i → i ≤ depth → word i ∈ letters)
    (hfilter : ∀ d, d < depth → mean = 0 ∨
      Timeline.states word t.edgeFn t.cost.get mean init d (word (d + 1)) ≤ 0) :
    Covers (iterate t letters probes mean depth initial)
      (Timeline.states word t.edgeFn t.cost.get mean init depth) := by
  induction depth with
  | zero => exact hinit
  | succ d ih =>
    exact advance_covers t letters probes mean (iterate t letters probes mean d initial)
      (hletters (d + 1) (by omega) (Nat.le_refl _))
      (ih (fun i hi hl => hletters i hi (by omega)) (fun i hi => hfilter i (by omega)))
      (hfilter d (Nat.lt_succ_self d))

theorem startCycle_covers (t : Table n) (letters : Array (Fin n)) (mean : Int)
    {j : Fin n} (hj : j ∈ letters) :
    Covers (startCycle t letters mean) (fun a => t.edgeFn j a - mean) := by
  refine ⟨(t.edge.get j).map (· - mean), Array.mem_map.mpr ⟨j, hj, rfl⟩, fun a => ?_⟩
  change ((t.edge.get j).map (· - mean))[a.val] ≤ t.edgeFn j a - mean
  rw [Vector.getElem_map]
  exact Int.le_refl _

theorem startAnchor_covers (t : Table n) (e : Fin n) :
    Covers (startAnchor t e) (AngleCycle.anchorInit t.edgeFn e) := by
  refine ⟨_, Array.mem_singleton.mpr rfl, fun a => ?_⟩
  change (Vector.ofFn fun a => if a = e then 0 else t.edgeFn e a)[a.val] ≤
    AngleCycle.anchorInit t.edgeFn e a
  simp only [Vector.getElem_ofFn, AngleCycle.anchorInit, Int.le_refl]

/-- Given an empty periodic search, no admissible word can satisfy its prefix deadlines. -/
theorem cycle_impossible (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (depth : Nat) {word : Nat → Fin n}
    (hcheck : cycleEmpty t letters probes mean depth = true)
    (hletters : ∀ i, word i ∈ letters)
    (hfilter : ∀ d, Timeline.states word t.edgeFn t.cost.get mean
      (fun a => t.edgeFn (word 0) a - mean) d (word (d + 1)) ≤ 0) : False := by
  have hcover := iterate_covers t letters probes mean depth
    (startCycle_covers t letters mean (hletters 0)) (fun i _ _ => hletters i)
    (fun d _ => Or.inr (hfilter d))
  have heq := Array.isEmpty_iff.mp hcheck
  obtain ⟨x, hx, _⟩ := hcover
  rw [heq] at hx
  exact Array.not_mem_empty x hx

/-- An anchored check yields the same strict bound for the exact state of any allowed word. -/
theorem anchor_lt_state (t : Table n) (letters probes : Array (Fin n)) (e : Fin n)
    (depth : Nat) (T : Int) {word : Nat → Fin n}
    (hcheck : anchorCheck t letters probes e depth T = true)
    (hletters : ∀ i, 1 ≤ i → i ≤ depth → word i ∈ letters) :
    T < Timeline.states word t.edgeFn t.cost.get 0 (AngleCycle.anchorInit t.edgeFn e) depth e := by
  obtain ⟨x, hx, hle⟩ := iterate_covers t letters probes 0 depth (startAnchor_covers t e) hletters
    (fun _ _ => Or.inl rfl)
  have hall := Array.all_eq_true_iff_forall_mem.mp hcheck
  exact Int.lt_of_lt_of_le (of_decide_eq_true (hall x hx)) (hle e)

/-- A periodic search can certify that an angular cycle is over its mean budget. -/
theorem cycle_gt_budget (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (depth : Nat) {m : Nat} (c : AngleCycle (Fin n) m)
    (hcheck : cycleEmpty t letters probes mean depth = true)
    (hletters : ∀ i, c.letter i ∈ letters) (hb : c.PairBounds t.edgeFn)
    (hlap : c.LapBounds t.edgeFn) (hp : c.CostBounds t.cost.get) :
    ((m + 1 : Nat) : ℝ) * (mean : ℝ) < c.total := by
  by_contra! hbudget
  obtain ⟨k, _, hk⟩ := c.exists_prefix_path mean hb hlap hp hbudget
  exact cycle_impossible t letters probes mean depth hcheck (fun i => hletters _) hk

/-- An anchored search can certify a strict lower bound on the total timeline length. -/
theorem anchor_gt_budget (t : Table n) (letters probes : Array (Fin n)) (e : Fin n)
    (T : Int) {m : Nat} (c : AngleCycle (Fin n) m)
    (hcheck : anchorCheck t letters probes e m T = true) (he : c.letter 0 = e)
    (hletters : ∀ i, 0 < i → c.letter i ∈ letters)
    (hb : c.AnchorBounds t.edgeFn) (hp : c.CostBounds t.cost.get) :
    (T : ℝ) < c.total := by
  have hm (i : Nat) (hi : 1 ≤ i) (him : i ≤ m) : c.letterAt i ∈ letters := by
    let j : Fin (m + 1) := ⟨i, by omega⟩
    change c.letterAt (j : Nat) ∈ letters
    rw [c.letterAt_val]
    exact hletters j (show 0 < i from hi)
  have hs := anchor_lt_state t letters probes e m T hcheck hm
  rw [← he] at hs
  exact (Int.cast_lt.mpr hs).trans_le (c.anchor_end_le_total hb hp)

end Packing37.Search
