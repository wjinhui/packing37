import Lean

namespace Packing37

abbrev Row (n : Nat) := Vector Int n
abbrev Frontier (n : Nat) := Array (Row n)

/-- A frontier covers a lower-bound row if one of its rows is no greater in any coordinate. -/
def Covers (rows : Frontier n) (v : Fin n → Int) : Prop :=
  ∃ x ∈ rows, ∀ a, x.get a ≤ v a

namespace Frontier

variable {n : Nat}

/-- Probe likely failures before testing all coordinates. -/
@[inline] def below (probes coords : Array (Fin n)) (a b : Row n) : Bool :=
  probes.all (fun k => a.get k ≤ b.get k) && coords.all (fun k => a.get k ≤ b.get k)

private theorem below_sound {probes : Array (Fin n)} {a b : Row n}
    (h : below probes (Array.finRange n) a b = true) (k : Fin n) : a.get k ≤ b.get k := by
  have hm : k ∈ Array.finRange n :=
    Array.mem_iff_getElem.mpr ⟨k.val, by simp, by simp⟩
  have hall := (Bool.and_eq_true_iff.mp h).2
  exact of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp hall k hm)

/-- Remove `i` in constant time by moving the last row into its place. -/
@[inline] private def eraseSwap (xs : Array α) (i : Nat) (hi : i < xs.size) : Array α :=
  (xs.set i (xs[xs.size - 1]'(by omega)) hi).pop

@[simp] private theorem size_eraseSwap (xs : Array α) (i : Nat) (hi : i < xs.size) :
    (eraseSwap xs i hi).size = xs.size - 1 := by simp [eraseSwap]

private theorem mem_eraseSwap_of_ne {xs : Array α} {i k : Nat} (hi : i < xs.size)
    (hk : k < xs.size) (hne : k ≠ i) : xs[k] ∈ eraseSwap xs i hi := by
  by_cases hlast : k = xs.size - 1
  · have hi' : i < (eraseSwap xs i hi).size := by simp; omega
    exact Array.mem_of_getElem (i := i) (h := hi') (by subst k; simp [eraseSwap])
  · have hk' : k < (eraseSwap xs i hi).size := by simp; omega
    exact Array.mem_of_getElem (i := k) (h := hk') (by simp [eraseSwap, Array.getElem_set, Ne.symm hne])

private theorem mem_of_mem_eraseSwap {xs : Array α} {i : Nat} {hi : i < xs.size} {z : α}
    (h : z ∈ eraseSwap xs i hi) : z ∈ xs := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp h
  have hk' : k < (xs.set i (xs[xs.size - 1]'(by omega)) hi).pop.size := hk
  change (xs.set i (xs[xs.size - 1]'(by omega)) hi).pop[k]'hk' ∈ xs
  rw [Array.getElem_pop, Array.getElem_set]
  split <;> exact Array.getElem_mem _

/-- Scan the current representatives once. Only use the reverse dominance test when the
last-letter coordinates tie, keeping the common case to one test per representative. -/
def insert (probes coords : Array (Fin n)) (j : Fin n) (x : Row n)
    (rows : Frontier n) : Frontier n := loop rows 0
where
  loop (rows : Frontier n) (i : Nat) : Frontier n :=
    if hi : i < rows.size then
      let y := rows[i]
      if below probes coords y x then rows
      else if x.get j == y.get j && below probes coords x y then
        loop (eraseSwap rows i hi) i
      else loop rows (i + 1)
    else rows.push x
  termination_by rows.size - i
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [size_eraseSwap])
    all_goals omega

private theorem insert_loop_covers (probes : Array (Fin n)) (j : Fin n) (x : Row n)
    (rows : Frontier n) (i : Nat) (z : Row n) (hz : z ∈ rows.push x) :
    Covers (insert.loop probes (Array.finRange n) j x rows i) z.get := by
  rw [insert.loop]
  by_cases hi : i < rows.size
  · simp only [dite_eq_left hi]
    split
    · rename_i h
      rcases Array.mem_push.mp hz with hz | rfl
      · exact ⟨z, hz, fun _ => Int.le_refl _⟩
      · exact ⟨rows[i], Array.getElem_mem hi, below_sound h⟩
    · split
      · rename_i h
        have hxy := below_sound (Bool.and_eq_true_iff.mp h).2
        rcases Array.mem_push.mp hz with hz | rfl
        · obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hz
          by_cases hk' : k = i
          · subst k
            obtain ⟨y, hy, hyx⟩ := insert_loop_covers probes j x (eraseSwap rows i hi) i x
              (Array.mem_push_self ..)
            exact ⟨y, hy, fun a => Int.le_trans (hyx a) (hxy a)⟩
          · exact insert_loop_covers probes j x (eraseSwap rows i hi) i _
              (Array.mem_push.mpr (.inl (mem_eraseSwap_of_ne hi hk hk')))
        · exact insert_loop_covers probes j z (eraseSwap rows i hi) i z (Array.mem_push_self ..)
      · exact insert_loop_covers probes j x rows (i + 1) z hz
  · exact ⟨z, by simpa only [dite_eq_right hi], fun _ => Int.le_refl _⟩
termination_by rows.size - i
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [size_eraseSwap])
  all_goals omega

/-- Even if a candidate is removed and the new row is then itself rejected, the
remaining rows cover both, by transitivity. -/
theorem insert_covers (probes : Array (Fin n)) (j : Fin n) (x : Row n)
    (rows : Frontier n) {z : Row n} (hz : z ∈ rows.push x) :
    Covers (insert probes (Array.finRange n) j x rows) z.get :=
  insert_loop_covers probes j x rows 0 z hz

private theorem mem_push_of_mem_insert_loop (probes coords : Array (Fin n)) (j : Fin n)
    (x : Row n) (rows : Frontier n) (i : Nat) {z : Row n}
    (hz : z ∈ insert.loop probes coords j x rows i) : z ∈ rows.push x := by
  rw [insert.loop] at hz
  by_cases hi : i < rows.size
  · simp only [dite_eq_left hi] at hz
    split at hz
    · exact Array.mem_push.mpr (.inl hz)
    · split at hz
      · rcases Array.mem_push.mp (mem_push_of_mem_insert_loop probes coords j x _ i hz) with h | h
        · exact Array.mem_push.mpr (.inl (mem_of_mem_eraseSwap h))
        · exact Array.mem_push.mpr (.inr h)
      · exact mem_push_of_mem_insert_loop probes coords j x rows (i + 1) hz
  · simpa only [dite_eq_right hi] using hz
termination_by rows.size - i
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [size_eraseSwap])
  all_goals omega

theorem mem_push_of_mem_insert (probes coords : Array (Fin n)) (j : Fin n) (x : Row n)
    (rows : Frontier n) {z : Row n} (hz : z ∈ insert probes coords j x rows) : z ∈ rows.push x :=
  mem_push_of_mem_insert_loop probes coords j x rows 0 hz

end Frontier
end Packing37
