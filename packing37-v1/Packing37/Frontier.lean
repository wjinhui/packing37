import Packing37.FrontierStep
import Init.Data.Array.Sort.Lemmas

namespace Packing37

namespace Frontier

variable {n : Nat}

private abbrev Entry (n : Nat) := Int × Row n

@[inline] private def startLE (a b : Entry n) : Bool := a.1 ≤ b.1

-- The stable sort preserves input order among entries with equal start times.
private def makeQueue (frontier : Frontier n) (mean : Int) (j : Fin n) : Array (Entry n) :=
  (frontier.filterMap fun v =>
    let s := v.get j
    if mean = 0 ∨ s ≤ 0 then some (s, v) else none).mergeSort startLE

private theorem mem_makeQueue {frontier : Frontier n} {mean : Int} {j : Fin n} {q : Entry n} :
    q ∈ makeQueue frontier mean j ↔
      q.1 = q.2.get j ∧ q.2 ∈ frontier ∧ (mean = 0 ∨ q.1 ≤ 0) := by
  simp only [makeQueue, Array.mem_mergeSort, Array.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hq⟩
    split at hq
    · cases hq
      exact ⟨rfl, hv, by assumption⟩
    · contradiction
  · rintro ⟨hs, hv, hf⟩
    obtain ⟨s, v⟩ := q
    change s = v.get j at hs
    subst s
    exact ⟨v, hv, ite_eq_left hf⟩

private def StartSorted (queue : Array (Entry n)) : Prop :=
  ∀ i k (hi : i < queue.size) (hk : k < queue.size), i ≤ k → queue[i].1 ≤ queue[k].1

private theorem makeQueue_sorted (frontier : Frontier n) (mean : Int) (j : Fin n) :
    StartSorted (makeQueue frontier mean j) := by
  let queue := makeQueue frontier mean j
  have hs : queue.toList.Pairwise (fun a b => a.1 ≤ b.1) := by
    change (makeQueue frontier mean j).toList.Pairwise _
    unfold makeQueue
    simpa only [startLE, decide_eq_true_eq] using
      (Array.pairwise_mergeSort (le := @startLE n)
        (fun a b c ab bc => by simp_all [startLE]; omega)
        (fun a b => by simp [startLE, Int.le_total])
        (xs := frontier.filterMap fun v =>
          let s := v.get j
          if mean = 0 ∨ s ≤ 0 then some (s, v) else none))
  intro i k hi hk hik
  obtain rfl | h := Nat.eq_or_lt_of_le hik
  · exact Int.le_refl _
  · exact hs.rel_getElem_of_lt (by simpa using hi) (by simpa using hk) h

@[inline] private def tighten (cut : Option Int) (c : Int) : Option Int :=
  some (min (cut.getD c) c)

private def sweepLoop (probes coords : Array (Fin n)) (g : Row n) (p mean : Int) (j : Fin n)
    (queue : Array (Entry n)) (i : Nat) (rows : Frontier n) (cut : Option Int) : Frontier n :=
  if hi : i < queue.size then
    let q := queue[i]
    if cut.any (· ≤ q.1) then rows
    else
      let r := next g q.2 q.1 p mean
      sweepLoop probes coords g p mean j queue (i + 1) (insert probes coords j r.1 rows)
        (tighten cut r.2)
  else rows
termination_by queue.size - i

/-- A cutoff is valid if a currently retained row certifies its direct-term bound. -/
private def ValidCut (g : Row n) (mean : Int) (rows : Frontier n) (cut : Option Int) : Prop :=
  ∀ c, cut = some c → ∃ x ∈ rows, ∀ a, x.get a + mean ≤ c + g.get a

private theorem valid_tighten (probes : Array (Fin n)) (j : Fin n) {g : Row n} {mean : Int}
    {rows : Frontier n} {cut : Option Int} {x : Row n} {c : Int}
    (hcut : ValidCut g mean rows cut) (hx : ∀ a, x.get a + mean ≤ c + g.get a) :
    ValidCut g mean (insert probes (Array.finRange n) j x rows) (tighten cut c) := by
  have lift (y : Row n) (hy : y ∈ rows.push x) (m : Int)
      (h : ∀ a, y.get a + mean ≤ m + g.get a) :
      ∃ z ∈ insert probes (Array.finRange n) j x rows, ∀ a, z.get a + mean ≤ m + g.get a := by
    obtain ⟨z, hz, hzy⟩ := insert_covers probes j x rows hy
    exact ⟨z, hz, fun a => by have := hzy a; have := h a; omega⟩
  intro m hm
  cases cut with
  | none =>
    simp [tighten] at hm
    subst m
    exact lift x (Array.mem_push_self ..) c hx
  | some d =>
    simp only [tighten, Option.getD_some, Option.some.injEq] at hm
    subst m
    rw [Int.min_def]
    split
    · obtain ⟨y, hy, hyc⟩ := hcut d rfl
      exact lift y (Array.mem_push.mpr (.inl hy)) d hyc
    · exact lift x (Array.mem_push_self ..) c hx

private theorem sweep_loop_covers (t : Table n) (probes : Array (Fin n)) (mean : Int) (j : Fin n)
    (queue : Array (Entry n)) (hsorted : StartSorted queue)
    (hstart : ∀ i (hi : i < queue.size), queue[i].1 = queue[i].2.get j)
    (i : Nat) (rows : Frontier n) (cut : Option Int)
    (hcut : ValidCut (t.edge.get j) mean rows cut) (w : Fin n → Int)
    (hw : Covers rows w ∨ ∃ (k : Nat) (hk : k < queue.size), i ≤ k ∧
      ∀ a, step t.edgeFn t.cost.get mean j queue[k].2.get a ≤ w a) :
    Covers (sweepLoop probes (Array.finRange n) (t.edge.get j) (t.cost.get j) mean j
      queue i rows cut) w := by
  rw [sweepLoop]
  by_cases hi : i < queue.size
  · simp only [dite_eq_left hi]
    split
    · rename_i hstop
      rcases hw with hw | ⟨k, hk, hik, hstep⟩
      · exact hw
      · cases hco : cut with
        | none => simp [hco] at hstop
        | some c =>
          have hc : c ≤ queue[i].1 := by simpa [hco] using hstop
          obtain ⟨x, hx, hxc⟩ := hcut c hco
          have hk' : c ≤ queue[k].2.get j := by
            rw [← hstart k hk]
            exact Int.le_trans hc (hsorted i k hi hk hik)
          exact ⟨x, hx, fun a => Int.le_trans
            (cutoff_sound t.edgeFn t.cost.get mean j hxc hk' a) (hstep a)⟩
    · let r := next (t.edge.get j) queue[i].2 queue[i].1 (t.cost.get j) mean
      have hr (a : Fin n) :
          r.1.get a = step t.edgeFn t.cost.get mean j queue[i].2.get a ∧
            r.1.get a + mean ≤ r.2 + t.edgeFn j a := by
        dsimp only [r]
        rw [hstart i hi]
        exact next_spec t j queue[i].2 mean a
      let up := insert probes (Array.finRange n) j r.1 rows
      change Covers (sweepLoop probes (Array.finRange n) (t.edge.get j) (t.cost.get j) mean j
        queue (i + 1) up (tighten cut r.2)) w
      refine sweep_loop_covers t probes mean j queue hsorted hstart (i + 1) up
        (tighten cut r.2) (valid_tighten probes j hcut (fun a => (hr a).2)) w ?_
      rcases hw with ⟨y, hy, hyw⟩ | ⟨k, hk, hik, hstep⟩
      · obtain ⟨z, hz, hzy⟩ := insert_covers probes j r.1 rows (Array.mem_push.mpr (.inl hy))
        exact .inl ⟨z, hz, fun a => Int.le_trans (hzy a) (hyw a)⟩
      · obtain rfl | hik := Nat.eq_or_lt_of_le hik
        · obtain ⟨z, hz, hzr⟩ := insert_covers probes j r.1 rows (Array.mem_push_self ..)
          exact .inl ⟨z, hz, fun a => Int.le_trans (hzr a) ((hr a).1 ▸ hstep a)⟩
        · exact .inr ⟨k, hk, hik, hstep⟩
  · rw [dite_eq_right hi]
    rcases hw with hw | ⟨k, hk, hik, _⟩
    · exact hw
    · omega
termination_by queue.size - i

private theorem sweep_loop_mem (probes coords : Array (Fin n)) (g : Row n) (p mean : Int)
    (j : Fin n) (queue : Array (Entry n)) (i : Nat) (rows : Frontier n) (cut : Option Int)
    {P : Row n → Prop} (hrows : ∀ x ∈ rows, P x)
    (hq : ∀ q ∈ queue, P (next g q.2 q.1 p mean).1) {x : Row n}
    (hx : x ∈ sweepLoop probes coords g p mean j queue i rows cut) : P x := by
  rw [sweepLoop] at hx
  by_cases hi : i < queue.size
  · simp only [dite_eq_left hi] at hx
    split at hx
    · exact hrows x hx
    · refine sweep_loop_mem probes coords g p mean j queue (i + 1) _ _ ?_ hq hx
      intro y hy
      rcases Array.mem_push.mp (mem_push_of_mem_insert probes coords j _ rows hy) with hy | rfl
      · exact hrows y hy
      · exact hq queue[i] (Array.getElem_mem hi)
  · exact hrows x (by simpa only [dite_eq_right hi] using hx)
termination_by queue.size - i

private def sweep (t : Table n) (probes coords : Array (Fin n)) (mean : Int) (frontier : Frontier n)
    (j : Fin n) : Frontier n :=
  sweepLoop probes coords (t.edge.get j) (t.cost.get j) mean j (makeQueue frontier mean j) 0 #[] none

private theorem sweep_covers (t : Table n) (probes : Array (Fin n)) (mean : Int)
    {frontier : Frontier n} (j : Fin n) {v : Row n} (hv : v ∈ frontier)
    (hf : mean = 0 ∨ v.get j ≤ 0) :
    Covers (sweep t probes (Array.finRange n) mean frontier j)
      (step t.edgeFn t.cost.get mean j v.get) := by
  let queue := makeQueue frontier mean j
  have hq : (v.get j, v) ∈ queue := mem_makeQueue.mpr ⟨rfl, hv, hf⟩
  obtain ⟨k, hk, heq⟩ := Array.mem_iff_getElem.mp hq
  refine sweep_loop_covers t probes mean j queue (makeQueue_sorted frontier mean j)
    (fun i hi => (mem_makeQueue.mp (Array.getElem_mem (xs := queue) hi)).1)
    0 #[] none (by simp [ValidCut]) _ (.inr ⟨k, hk, Nat.zero_le _, ?_⟩)
  rw [heq]
  exact fun _ => Int.le_refl _

private theorem sweep_mem (t : Table n) (probes coords : Array (Fin n)) (mean : Int)
    {frontier : Frontier n} (j : Fin n) {x : Row n}
    (hx : x ∈ sweep t probes coords mean frontier j) :
    ∃ v ∈ frontier, (mean = 0 ∨ v.get j ≤ 0) ∧
      ∀ a, x.get a = step t.edgeFn t.cost.get mean j v.get a := by
  refine sweep_loop_mem probes coords (t.edge.get j) (t.cost.get j) mean j
    (makeQueue frontier mean j) 0 #[] none
    (P := fun x => ∃ v ∈ frontier, (mean = 0 ∨ v.get j ≤ 0) ∧
      ∀ a, x.get a = step t.edgeFn t.cost.get mean j v.get a) (by simp) ?_ hx
  intro q hq
  obtain ⟨hs, hv, hf⟩ := mem_makeQueue.mp hq
  refine ⟨q.2, hv, hs ▸ hf, fun a => ?_⟩
  rw [hs]
  exact (next_spec t j q.2 mean a).1

end Frontier

/-- Advance one prefix position. `letters` contains the allowed choices (use `Array.finRange n`
for all choices); every coordinate, including any terminal-only letter, is still updated. -/
def advance (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (frontier : Frontier n) : Frontier n :=
  let coords := Array.finRange n
  letters.flatMap (Frontier.sweep t probes coords mean frontier)

/-- Pruning only removes rows: each output is itself an eligible recurrence step. -/
theorem mem_advance (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (frontier : Frontier n) {x : Row n} (hx : x ∈ advance t letters probes mean frontier) :
    ∃ j ∈ letters, ∃ v ∈ frontier, (mean = 0 ∨ v.get j ≤ 0) ∧
      ∀ a, x.get a = step t.edgeFn t.cost.get mean j v.get a := by
  obtain ⟨j, hj, hx⟩ := Array.mem_flatMap.mp hx
  exact ⟨j, hj, Frontier.sweep_mem t probes (Array.finRange n) mean j hx⟩

/-- Every eligible step from a retained row has a componentwise lower representative. -/
theorem advance_covers_row (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (frontier : Frontier n) {j : Fin n} (hj : j ∈ letters) {v : Row n} (hv : v ∈ frontier)
    (hf : mean = 0 ∨ v.get j ≤ 0) :
    Covers (advance t letters probes mean frontier) (step t.edgeFn t.cost.get mean j v.get) := by
  obtain ⟨x, hx, hle⟩ := Frontier.sweep_covers t probes mean j hv hf
  exact ⟨x, Array.mem_flatMap_of_mem hj hx, hle⟩

/-- Coverage propagates to every admissible next prefix. When `mean ≠ 0`, a covering
row passes the `≤ 0` filter whenever the covered row does. -/
theorem advance_covers (t : Table n) (letters probes : Array (Fin n)) (mean : Int)
    (frontier : Frontier n) {j : Fin n} (hj : j ∈ letters) {w : Fin n → Int}
    (hw : Covers frontier w) (hf : mean = 0 ∨ w j ≤ 0) :
    Covers (advance t letters probes mean frontier) (step t.edgeFn t.cost.get mean j w) := by
  obtain ⟨v, hv, hvw⟩ := hw
  have hvf : mean = 0 ∨ v.get j ≤ 0 := hf.imp_right (Int.le_trans (hvw j))
  obtain ⟨x, hx, hle⟩ := advance_covers_row t letters probes mean frontier hj hv hvf
  exact ⟨x, hx, fun a => Int.le_trans (hle a) (step_mono t.edgeFn t.cost.get mean j hvw a)⟩

end Packing37
