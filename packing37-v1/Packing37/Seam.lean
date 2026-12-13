module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Packing37.Timeline

@[expose] public section

namespace Packing37

noncomputable section

/-- The common shift exists before choosing the orientation. The hypothesis for `i = j`
is the one-turn bound for a single selected marking. -/
theorem exists_signed_seam {ι : Type*} (s : Finset ι) (angle width : ι → ℝ) {U : ℝ}
    (hU : 0 ≤ U) (hangle : ∀ i ∈ s, 0 ≤ angle i ∧ angle i ≤ turn)
    (hwidth : ∀ i ∈ s, width i ≤ U)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, width i + width j ≤ angle i + turn - angle j) :
    ∃ z, -U ≤ z ∧ z ≤ U ∧ ∀ i ∈ s, width i + z ≤ angle i ∧ width i - z ≤ turn - angle i := by
  by_cases hs : s.Nonempty
  · let lower (i : ι) := width i - (turn - angle i)
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s lower hs
    refine ⟨max (-U) (lower k), le_max_left _ _, max_le (by linarith) ?_, fun i hi => ?_⟩
    · dsimp [lower]
      linarith [(hangle k hk).2, hwidth k hk]
    · have hl := (hmax i hi).trans (le_max_right (-U) (lower k))
      change width i - (turn - angle i) ≤ _ at hl
      have hu : max (-U) (lower k) ≤ angle i - width i := by
        apply max_le
        · linarith [(hangle i hi).1, hwidth i hi]
        · dsimp [lower]
          linarith [hcross i hi k hk]
      constructor <;> linarith
  · refine ⟨0, by linarith, hU, fun i hi => ?_⟩
    exact (hs ⟨i, hi⟩).elim

namespace AngleCycle

variable {α : Type*} {n : ℕ}

/-- Reflection of the cyclic order fixes the anchor and reverses the noninitial indices. -/
def reflectIndex (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv n).trans (Equiv.optionCongr Fin.revPerm)).trans (finSuccEquiv n).symm

@[simp] theorem reflectIndex_zero : reflectIndex n 0 = 0 := by simp [reflectIndex]

@[simp] theorem reflectIndex_succ (i : Fin n) : reflectIndex n i.succ = i.rev.succ := by
  simp [reflectIndex]

@[simp] theorem reflectIndex_pos (i : Fin (n + 1)) : 0 < reflectIndex n i ↔ 0 < i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp only [reflectIndex_succ, Fin.succ_pos]

def reflect (c : AngleCycle α n) : AngleCycle α n where
  angle := Fin.cases 0 (fun i => turn - c.angle i.rev.succ)
  fee i := c.fee (reflectIndex n i)
  letter i := c.letter (reflectIndex n i)
  angle_zero := Fin.cases_zero
  angle_le_turn := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cases_zero] using turn_pos.le
    | succ i =>
      simp only [Fin.cases_succ]
      linarith [c.angle_nonneg i.rev.succ]
  angle_mono := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, le_refl]
      | succ j =>
        simp only [Fin.cases_zero, Fin.cases_succ]
        linarith [c.angle_le_turn j.rev.succ]
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge hij (Fin.succ_pos i)).elim
      | succ j =>
        simp only [Fin.cases_succ]
        have hrev : j.rev.succ ≤ i.rev.succ := by
          simpa using hij
        linarith [c.angle_mono hrev]
  fee_nonneg i := c.fee_nonneg (reflectIndex n i)

@[simp] theorem reflect_angle_succ (c : AngleCycle α n) (i : Fin n) :
    c.reflect.angle i.succ = turn - c.angle i.rev.succ := by simp [reflect]

@[simp] theorem reflect_letter (c : AngleCycle α n) (i : Fin (n + 1)) :
    c.reflect.letter i = c.letter (reflectIndex n i) := rfl

@[simp] theorem reflect_fee (c : AngleCycle α n) (i : Fin (n + 1)) :
    c.reflect.fee i = c.fee (reflectIndex n i) := rfl

@[simp] theorem reflect_total (c : AngleCycle α n) : c.reflect.total = c.total := by
  unfold total
  exact congrArg (turn + ·) (Equiv.sum_comp (reflectIndex n) c.fee)

/-- A reflection reverses both directions. The unstrengthened pair table is symmetric. -/
theorem PairBounds.reflect {c : AngleCycle α n} {edge : α → α → Int} (h : c.PairBounds edge)
    (hsym : ∀ a b, edge a b = edge b a) : c.reflect.PairBounds edge := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j =>
      obtain ⟨hf, hb⟩ := h (Fin.succ_pos j.rev)
      simp only [reflect_letter, reflectIndex_zero, reflectIndex_succ, reflect_fee,
        c.reflect.angle_zero, c.angle_zero, reflect_angle_succ] at *
      have he := congrArg (fun x : Int => (x : ℝ)) (hsym (c.letter 0) (c.letter j.rev.succ))
      constructor <;> linarith
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j =>
      have hrev : j.rev.succ < i.rev.succ := by
        simpa only [Fin.succ_lt_succ_iff, Fin.rev_lt_rev] using hij
      obtain ⟨hf, hb⟩ := h hrev
      simp only [reflect_letter, reflectIndex_succ, reflect_fee, reflect_angle_succ]
      have he := congrArg (fun x : Int => (x : ℝ))
        (hsym (c.letter i.rev.succ) (c.letter j.rev.succ))
      constructor <;> linarith

theorem CostBounds.reflect {c : AngleCycle α n} {cost : α → Int} (h : c.CostBounds cost) :
    c.reflect.CostBounds cost := fun i => h (reflectIndex n i)

/-- The two strengthened angular bounds corresponding to a seam offset `z`. -/
def SeamValid (c : AngleCycle α n) (selected : α → Prop) (width : α → Int) (z : ℝ) : Prop :=
  ∀ ⦃i : Fin (n + 1)⦄, 0 < i → selected (c.letter i) →
    (width (c.letter i) : ℝ) + z ≤ c.angle i ∧
    (width (c.letter i) : ℝ) - z ≤ turn - c.angle i

/-- The cross-cut angular bound between all selected nonanchor indices (including the diagonal). -/
def SeamCross (c : AngleCycle α n) (selected : α → Prop) (width : α → Int) : Prop :=
  ∀ ⦃i j : Fin (n + 1)⦄, 0 < i → 0 < j → selected (c.letter i) → selected (c.letter j) →
    (width (c.letter i) : ℝ) + (width (c.letter j) : ℝ) ≤ c.angle i + turn - c.angle j

/-- The cross-cut bound follows from the backwards angular lower bound for each pair,
and the one-turn diagonal bound for each selected index. -/
theorem seamCross_of_directions {c : AngleCycle α n} {selected : α → Prop} {width : α → Int}
    (hdiag : ∀ ⦃i : Fin (n + 1)⦄, 0 < i → selected (c.letter i) →
      2 * (width (c.letter i) : ℝ) ≤ turn)
    (hpair : ∀ ⦃i j : Fin (n + 1)⦄, 0 < i → i < j → selected (c.letter i) →
      selected (c.letter j) →
      (width (c.letter i) : ℝ) + (width (c.letter j) : ℝ) ≤ turn + c.angle i - c.angle j) :
    c.SeamCross selected width := by
  intro i j hi hj hsi hsj
  rcases lt_or_ge i j with hij | hji
  · simpa only [add_comm (c.angle i) turn] using hpair hi hij hsi hsj
  · linarith [hdiag hi hsi, hdiag hj hsj, c.angle_mono hji]

theorem SeamValid.reflect {c : AngleCycle α n} {selected : α → Prop} {width : α → Int}
    {z : ℝ} (h : c.SeamValid selected width z) : c.reflect.SeamValid selected width (-z) := by
  intro i hi hsi
  cases i using Fin.cases with
  | zero => exact (lt_irrefl _ hi).elim
  | succ i =>
    simp only [reflect_letter, reflectIndex_succ] at hsi
    obtain ⟨hl, hr⟩ := h (Fin.succ_pos i.rev) hsi
    simp only [reflect_letter, reflectIndex_succ, reflect_angle_succ]
    constructor <;> linarith

/-- In one of the two orientations there is a common nonnegative seam shift. The result
covers an empty selection and angle ties at the anchor. -/
theorem exists_seam_orientation (c : AngleCycle α n) (selected : α → Prop) (width : α → Int)
    {U : ℝ} (hU : 0 ≤ U) (hwidth : ∀ ⦃i : Fin (n + 1)⦄, 0 < i → selected (c.letter i) →
      (width (c.letter i) : ℝ) ≤ U) (hcross : c.SeamCross selected width) :
    ∃ d : AngleCycle α n, (d = c ∨ d = c.reflect) ∧
      ∃ z, 0 ≤ z ∧ z ≤ U ∧ d.SeamValid selected width z := by
  classical
  let s := Finset.univ.filter (fun i : Fin (n + 1) => 0 < i ∧ selected (c.letter i))
  have hmem {i : Fin (n + 1)} : i ∈ s ↔ 0 < i ∧ selected (c.letter i) := by simp [s]
  obtain ⟨z, hl, hr, hs⟩ := exists_signed_seam s c.angle (fun i => (width (c.letter i) : ℝ)) hU
    (fun i _ => ⟨c.angle_nonneg i, c.angle_le_turn i⟩)
    (fun _ hi => hwidth (hmem.mp hi).1 (hmem.mp hi).2)
    (fun _ hi _ hj => hcross (hmem.mp hi).1 (hmem.mp hj).1 (hmem.mp hi).2 (hmem.mp hj).2)
  have hv : c.SeamValid selected width z := fun {_} hi hsi => hs _ (hmem.mpr ⟨hi, hsi⟩)
  by_cases hz : 0 ≤ z
  · exact ⟨c, Or.inl rfl, z, hz, hr, hv⟩
  · exact ⟨c.reflect, Or.inr rfl, -z, by linarith, by linarith, hv.reflect⟩

/-- Apply (149) on exactly the selected anchor edges, rounding each half fee down. -/
def seamEdges [DecidableEq α] (edge : α → α → Int) (cost : α → Int) (e : α)
    (selected : α → Prop) [DecidablePred selected] (width : α → Int) (lo hi : Int) (a b : α) : Int :=
  if a = e ∧ b ≠ e ∧ selected b then
    max (edge a b) (width b + cost b / 2 + lo)
  else if b = e ∧ a ≠ e ∧ selected a then
    max (edge a b) (width a + cost a / 2 - hi)
  else edge a b

private theorem cast_half_cost_le {p : Int} {q : ℝ} (hp : (p : ℝ) ≤ q) :
    ((p / 2 : Int) : ℝ) ≤ q / 2 := by
  have h := Int.ediv_mul_le p (b := 2) (by decide)
  have h' : ((p / 2 : Int) : ℝ) * 2 ≤ (p : ℝ) := by exact_mod_cast h
  linarith

theorem AnchorBounds.seamEdges [DecidableEq α] {c : AngleCycle α n} {edge : α → α → Int}
    {cost width : α → Int} {selected : α → Prop} [DecidablePred selected] {z : ℝ} {lo hi : Int}
    (base : c.AnchorBounds edge) (fees : c.CostBounds cost)
    (ordinary : ∀ ⦃i : Fin (n + 1)⦄, 0 < i → c.letter i ≠ c.letter 0)
    (seam : c.SeamValid selected width z) (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ)) :
    c.AnchorBounds (AngleCycle.seamEdges edge cost (c.letter 0) selected width lo hi) := by
  have hzfee := c.fee_nonneg 0
  refine ⟨?_, ?_⟩
  · intro i j hij
    unfold AngleCycle.seamEdges
    have hj : 0 < j := (Fin.zero_le _).trans_lt hij
    have horj := ordinary hj
    by_cases hi0 : i = 0
    · subst i
      by_cases hsel : selected (c.letter j)
      · simp [horj, hsel, Int.cast_max]
        refine ⟨base.1 hij, ?_⟩
        have hb := (seam hj hsel).1
        have hp := cast_half_cost_le (fees j)
        rw [c.angle_zero]
        linarith
      · simpa [horj, hsel] using base.1 hij
    · have hori := ordinary (Fin.pos_iff_ne_zero.mpr hi0)
      simpa [hori, horj] using base.1 hij
  · intro i hi0
    unfold AngleCycle.seamEdges
    have hori := ordinary hi0
    by_cases hsel : selected (c.letter i)
    · simp [hori, hsel, Int.cast_max]
      refine ⟨base.2 hi0, ?_⟩
      have hb := (seam hi0 hsel).2
      have hp := cast_half_cost_le (fees i)
      linarith
    · simpa [hori, hsel] using base.2 hi0

end AngleCycle
end
end Packing37
