module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Packing37.Recurrence

@[expose] public section

namespace Packing37

noncomputable section

/-- Angles are in millidegrees. -/
def turn : ℝ := 360000

theorem turn_pos : 0 < turn := by norm_num [turn]

/-- The total fee of all markings strictly before `i`. -/
def prefixFee (fee : ℕ → ℝ) (i : ℕ) : ℝ := ∑ h ∈ Finset.range i, fee h

@[simp] theorem prefixFee_zero (fee : ℕ → ℝ) : prefixFee fee 0 = 0 := by
  simp [prefixFee]

theorem prefixFee_succ (fee : ℕ → ℝ) (i : ℕ) :
    prefixFee fee (i + 1) = prefixFee fee i + fee i :=
  Finset.sum_range_succ _ _

theorem prefixFee_add (fee : ℕ → ℝ) (i j : ℕ) :
    prefixFee fee (i + j) = prefixFee fee i + prefixFee (fun h => fee (i + h)) j :=
  Finset.sum_range_add _ _ _

/-- The timeline of markings after inserting fees (formula (2) uses `SeparatedBy`). -/
structure Timeline (α : Type*) where
  letter : ℕ → α
  fee : ℕ → ℝ
  time : ℕ → ℝ

namespace Timeline

variable {α : Type*}

/-- The pairwise lower bound, including the complete fees of the intervening markings. -/
def SeparatedBy (s : Timeline α) (edge : α → α → Int) (i j : ℕ) : Prop :=
  (edge (s.letter i) (s.letter j) : ℝ) + prefixFee s.fee j - prefixFee s.fee (i + 1) ≤
    s.time j - s.time i

/-- Insert the fees in order, with each marking in the middle of its own fee segment. -/
def insert (letter : ℕ → α) (angle fee : ℕ → ℝ) : Timeline α where
  letter := letter
  fee := fee
  time i := angle i + prefixFee fee i + fee i / 2

theorem insert_separatedBy_iff (letter : ℕ → α) (angle fee : ℕ → ℝ)
    (edge : α → α → Int) (i j : ℕ) :
    (insert letter angle fee).SeparatedBy edge i j ↔
      (edge (letter i) (letter j) : ℝ) ≤ angle j - angle i + (fee i + fee j) / 2 := by
  simp only [SeparatedBy, insert, prefixFee_succ]
  constructor <;> intro h <;> linarith

/-- Drop the first `k` markings; times need not be translated, as only differences matter. -/
def shift (s : Timeline α) (k : ℕ) : Timeline α where
  letter i := s.letter (k + i)
  fee i := s.fee (k + i)
  time i := s.time (k + i)

theorem shift_separatedBy {s : Timeline α} (k : ℕ) {edge : α → α → Int} {i j : ℕ}
    (h : s.SeparatedBy edge (k + i) (k + j)) : (s.shift k).SeparatedBy edge i j := by
  simp only [SeparatedBy, shift]
  unfold SeparatedBy at h
  rw [show k + i + 1 = k + (i + 1) by omega, prefixFee_add s.fee k j,
    prefixFee_add s.fee k (i + 1)] at h
  linarith

/-- The exact recurrence after processing markings `1, …, d`, not including marking 0. -/
def states (letter : ℕ → α) (edge : α → α → Int) (cost : α → Int) (mean : Int)
    (init : α → Int) : ℕ → α → Int
  | 0 => init
  | d + 1 => step edge cost mean (letter (d + 1)) (states letter edge cost mean init d)

/-- With the next marking numbered `d`, a state lower-bounds every remaining time through
`last`, after removing the mean offset and all future fees strictly before that marking. -/
def StateBound (s : Timeline α) (mean : Int) (last d : ℕ) (v : α → Int) : Prop :=
  ∀ ⦃i : ℕ⦄, d ≤ i → i ≤ last →
    (v (s.letter i) : ℝ) ≤ s.time i - s.time 0 - (d : ℝ) * (mean : ℝ) -
      (prefixFee s.fee i - prefixFee s.fee d)

theorem StateBound.next {s : Timeline α} {mean : Int} {last d : ℕ} {v : α → Int}
    (h : s.StateBound mean last d v) (hd : d ≤ last) :
    (v (s.letter d) : ℝ) ≤ s.time d - s.time 0 - (d : ℝ) * (mean : ℝ) := by
  simpa using h le_rfl hd

theorem StateBound.advance {s : Timeline α} {mean : Int} {last d : ℕ} {v : α → Int}
    {edge : α → α → Int} {cost : α → Int}
    (h : s.StateBound mean last d v)
    (hfee : d < last → (cost (s.letter d) : ℝ) ≤ s.fee d)
    (hpair : ∀ ⦃i⦄, d < i → i ≤ last → s.SeparatedBy edge d i) :
    s.StateBound mean last (d + 1) (step edge cost mean (s.letter d) v) := by
  intro i hdi hil
  have hd : d < i := hdi
  have hf := hfee (hd.trans_le hil)
  have hlower := h (Nat.le_of_lt hd) hil
  have hcur := h.next (hd.le.trans hil)
  have hgap := hpair hd hil
  unfold SeparatedBy at hgap
  simp only [step, Int.cast_sub, Int.cast_max, Int.cast_add, Nat.cast_add, Nat.cast_one]
  apply sub_le_iff_le_add.mpr
  apply max_le
  · rw [prefixFee_succ]
    linarith
  · linarith

/-- Repeated application of the real-time invariant. No condition on the sign of `mean`
is required, and the proof does not use any pruning rule. -/
theorem states_bound {s : Timeline α} {edge : α → α → Int} {cost : α → Int}
    {mean : Int} {last : ℕ} {init : α → Int}
    (hinit : s.StateBound mean last 1 init)
    (hfee : ∀ ⦃i⦄, 1 ≤ i → i < last → (cost (s.letter i) : ℝ) ≤ s.fee i)
    (hpair : ∀ ⦃i j⦄, 1 ≤ i → i < j → j ≤ last → s.SeparatedBy edge i j)
    (d : ℕ) : s.StateBound mean last (d + 1) (states s.letter edge cost mean init d) := by
  induction d with
  | zero => exact hinit
  | succ d ih =>
    exact ih.advance (fun hd => hfee (by omega) hd)
      (fun {_} hij hj => hpair (by omega) hij hj)

theorem initial_bound {s : Timeline α} {edge : α → α → Int} {mean : Int} {last : ℕ}
    (hpair : ∀ ⦃i⦄, 0 < i → i ≤ last → s.SeparatedBy edge 0 i) :
    s.StateBound mean last 1 (fun a => edge (s.letter 0) a - mean) := by
  intro i hi hil
  have h := hpair hi hil
  simp only [SeparatedBy] at h
  simp only [Int.cast_sub, Nat.cast_one, one_mul]
  linarith

/-- An infinite timeline under the prescribed mean gives a legal exact recurrence path
of every finite length, starting with its first letter. -/
theorem prefix_path {s : Timeline α} {edge : α → α → Int} {cost : α → Int} {mean : Int}
    (hfee : ∀ i, (cost (s.letter i) : ℝ) ≤ s.fee i)
    (hpair : ∀ ⦃i j⦄, i < j → s.SeparatedBy edge i j)
    (hmean : ∀ i, s.time i - s.time 0 ≤ (i : ℝ) * (mean : ℝ)) (d : ℕ) :
    states s.letter edge cost mean (fun a => edge (s.letter 0) a - mean) d
        (s.letter (d + 1)) ≤ 0 := by
  have h := (states_bound (mean := mean) (last := d + 1)
    (initial_bound fun {_} hi _ => hpair hi)
    (fun {i} _ _ => hfee i) (fun {_ _} _ hij _ => hpair hij) d).next le_rfl
  have hnonpos : (↑(states s.letter edge cost mean (fun a => edge (s.letter 0) a - mean) d
      (s.letter (d + 1))) : ℝ) ≤ 0 := h.trans (sub_nonpos.mpr (hmean (d + 1)))
  exact_mod_cast hnonpos

/-- Rotate a periodic sequence at a maximizer of `time i - i * mean`. The resulting mean
bound applies at any future index, even across several turns. -/
theorem exists_shift_mean (s : Timeline α) {period : ℕ} {total : ℝ} (mean : Int)
    (hp : 0 < period) (hperiod : ∀ i, s.time (i + period) = s.time i + total)
    (hmean : total ≤ (period : ℝ) * (mean : ℝ)) :
    ∃ k < period, ∀ j, (s.shift k).time j - (s.shift k).time 0 ≤ (j : ℝ) * (mean : ℝ) := by
  let f (i : ℕ) : ℝ := s.time i - (i : ℝ) * (mean : ℝ)
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image (Finset.range period) f ⟨0, Finset.mem_range.mpr hp⟩
  have hall (i : ℕ) : f i ≤ f k := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i < period
      · exact hmax i (Finset.mem_range.mpr hi)
      · have hdecomp : i - period + period = i := by omega
        have hlt : i - period < i := by omega
        have hstep : f (i - period + period) ≤ f (i - period) := by
          simp only [f, hperiod, Nat.cast_add]
          linarith
        rw [hdecomp] at hstep
        exact hstep.trans (ih _ hlt)
  refine ⟨k, Finset.mem_range.mp hk, fun j => ?_⟩
  have h := hall (k + j)
  simp only [f, Nat.cast_add] at h
  simp only [shift, Nat.add_zero]
  linarith

end Timeline

/-- Sort a finite angle map, putting a chosen minimum first even when angles tie. -/
theorem exists_ordered_angle_equiv {ι : Type*} [Fintype ι] {n : ℕ}
    (hcard : Fintype.card ι = n + 1) (anchor : ι) (angle : ι → ℝ)
    (hmin : ∀ i, angle anchor ≤ angle i) :
    ∃ e : Fin (n + 1) ≃ ι, e 0 = anchor ∧ Monotone (fun i => angle (e i)) := by
  classical
  let e₀ := Fintype.equivFinOfCardEq hcard
  let rank := e₀.trans (Equiv.swap (e₀ anchor) 0)
  let key (i : ι) := toLex (angle i, rank i)
  have hkey : Function.Injective key := fun _ _ h =>
    rank.injective (congrArg Prod.snd (toLex.injective h))
  let _ : LinearOrder ι := LinearOrder.lift' key hkey
  let s : Finset ι := Finset.univ
  have hs : s.card = n + 1 := Finset.card_univ.trans hcard
  let sorted := s.orderIsoOfFin hs
  let e : Fin (n + 1) ≃ ι := sorted.toEquiv.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
  refine ⟨e, ?_, ?_⟩
  · have hleast (i : ι) : anchor ≤ i := by
      change key anchor ≤ key i
      rw [Prod.Lex.toLex_le_toLex]
      rcases (hmin i).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by simp [rank]⟩
    let a : s := ⟨anchor, Finset.mem_univ _⟩
    have h := sorted.monotone (Fin.zero_le (sorted.symm a))
    rw [sorted.apply_symm_apply] at h
    exact le_antisymm (show (e 0 : ι) ≤ anchor from h) (hleast (e 0))
  · intro i j hij
    have h : key (e i) ≤ key (e j) := sorted.monotone hij
    rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- The nonempty list of markings in one turn, anchored at the first direction. Equal
angles are permitted. A point in the first direction may also be represented at `turn`. -/
structure AngleCycle (α : Type*) (n : ℕ) where
  angle : Fin (n + 1) → ℝ
  fee : Fin (n + 1) → ℝ
  letter : Fin (n + 1) → α
  angle_mono : Monotone angle
  angle_zero : angle 0 = 0
  angle_le_turn : ∀ i, angle i ≤ turn
  fee_nonneg : ∀ i, 0 ≤ fee i

namespace AngleCycle

variable {α : Type*} {n : ℕ} (c : AngleCycle α n)

/-- An arbitrary finite map of angles measured from a minimal direction, possibly with
other markings in that direction, admits a cycle ordered from the chosen anchor. -/
theorem exists_of_angles {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = n + 1)
    (anchor : ι) (angle fee : ι → ℝ) (letter : ι → α)
    (hspan : ∀ i, angle anchor ≤ angle i ∧ angle i ≤ angle anchor + turn)
    (hfee : ∀ i, 0 ≤ fee i) :
    ∃ (e : Fin (n + 1) ≃ ι) (d : AngleCycle α n), e 0 = anchor ∧
      (∀ i, d.angle i = angle (e i) - angle anchor) ∧
      (∀ i, d.fee i = fee (e i)) ∧ (∀ i, d.letter i = letter (e i)) := by
  obtain ⟨e, hanchor, hmono⟩ := exists_ordered_angle_equiv hcard anchor angle (fun i => (hspan i).1)
  let d : AngleCycle α n := {
    angle := fun i => angle (e i) - angle anchor
    fee := fun i => fee (e i)
    letter := fun i => letter (e i)
    angle_mono := fun _ _ hij => sub_le_sub_right (hmono hij) _
    angle_zero := by simp [hanchor]
    angle_le_turn := fun i => sub_le_iff_le_add.mpr (by simpa only [add_comm turn] using (hspan (e i)).2)
    fee_nonneg := fun i => hfee (e i) }
  exact ⟨e, d, hanchor, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem angle_nonneg (i : Fin (n + 1)) : 0 ≤ c.angle i := by
  rw [← c.angle_zero]
  exact c.angle_mono (Fin.zero_le i)

/-- Lower bounds for angle plus the two half-fees, in each direction between distinct
markings. These assumptions refer only to the single input turn. -/
def PairBounds (edge : α → α → Int) : Prop :=
  ∀ ⦃i j : Fin (n + 1)⦄, i < j →
    (edge (c.letter i) (c.letter j) : ℝ) ≤ c.angle j - c.angle i + (c.fee i + c.fee j) / 2 ∧
    (edge (c.letter j) (c.letter i) : ℝ) ≤
      turn + c.angle i - c.angle j + (c.fee i + c.fee j) / 2

/-- A pair of occurrences of the very same point receives a one-turn angular lower bound. -/
def LapBounds (edge : α → α → Int) : Prop :=
  ∀ i, (edge (c.letter i) (c.letter i) : ℝ) ≤ turn + c.fee i

theorem lapBounds_of_le_turn {edge : α → α → Int}
    (hle : ∀ a, (edge a a : ℝ) ≤ turn) : c.LapBounds edge := fun i =>
  (hle (c.letter i)).trans (le_add_of_nonneg_right (c.fee_nonneg i))

/-- The two directed distances can be supplied without referring to the index order. -/
theorem pairBounds_of_abs {edge : α → α → Int}
    (h : ∀ ⦃i j : Fin (n + 1)⦄, i ≠ j →
      (edge (c.letter i) (c.letter j) : ℝ) ≤ |c.angle j - c.angle i| + (c.fee i + c.fee j) / 2 ∧
      (edge (c.letter i) (c.letter j) : ℝ) ≤
        turn - |c.angle j - c.angle i| + (c.fee i + c.fee j) / 2) : c.PairBounds edge := by
  intro i j hij
  have hm := c.angle_mono hij.le
  have hf := (h hij.ne).1
  have hb := (h hij.ne').2
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hf
  rw [abs_of_nonpos (sub_nonpos.mpr hm)] at hb
  exact ⟨hf, by linarith⟩

def CostBounds (cost : α → Int) : Prop := ∀ i, (cost (c.letter i) : ℝ) ≤ c.fee i

/-- Bounds needed on the single turn from the first marking through its next occurrence.
Reverse bounds not incident to the anchor are immaterial. -/
def AnchorBounds (edge : α → α → Int) : Prop :=
  (∀ ⦃i j : Fin (n + 1)⦄, i < j →
    (edge (c.letter i) (c.letter j) : ℝ) ≤ c.angle j - c.angle i + (c.fee i + c.fee j) / 2) ∧
  (∀ ⦃i : Fin (n + 1)⦄, 0 < i →
    (edge (c.letter i) (c.letter 0) : ℝ) ≤ turn - c.angle i + (c.fee i + c.fee 0) / 2)

theorem PairBounds.anchor {c : AngleCycle α n} {edge : α → α → Int} (h : c.PairBounds edge) :
    c.AnchorBounds edge := by
  refine ⟨fun {_ _} hij => (h hij).1, fun {_} hi => ?_⟩
  simpa [c.angle_zero, add_comm (c.fee (0 : Fin (n + 1)))] using (h hi).2

def residue (n i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

@[simp] theorem residue_val (i : Fin (n + 1)) : residue n i = i := by
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp] theorem residue_zero (n : ℕ) : residue n 0 = 0 := by
  exact Fin.ext (Nat.zero_mod _)

@[simp] theorem residue_add_period (n i : ℕ) : residue n (i + (n + 1)) = residue n i :=
  Fin.ext (Nat.add_mod_right i (n + 1))

theorem residue_period (n : ℕ) : residue n (n + 1) = 0 := by
  simpa only [Nat.zero_add, residue_zero] using residue_add_period n 0

/-- Nondecreasing lift of the angles to the line, extended one turn at a time. -/
def angleAt (i : ℕ) : ℝ := c.angle (residue n i) + (i / (n + 1) : ℕ) * turn

def feeAt (i : ℕ) : ℝ := c.fee (residue n i)

def letterAt (i : ℕ) : α := c.letter (residue n i)

@[simp] theorem angleAt_val (i : Fin (n + 1)) : c.angleAt i = c.angle i := by
  simp [angleAt, Nat.div_eq_of_lt i.isLt]

@[simp] theorem angleAt_zero : c.angleAt 0 = 0 := by
  simp [angleAt, c.angle_zero]

@[simp] theorem angleAt_period : c.angleAt (n + 1) = turn := by
  simp [angleAt, residue_period, c.angle_zero]

@[simp] theorem feeAt_val (i : Fin (n + 1)) : c.feeAt i = c.fee i := by
  simp [feeAt]

@[simp] theorem feeAt_zero : c.feeAt 0 = c.fee 0 := by simp [feeAt]

@[simp] theorem feeAt_period : c.feeAt (n + 1) = c.fee 0 := by
  simp [feeAt, residue_period]

@[simp] theorem letterAt_val (i : Fin (n + 1)) : c.letterAt i = c.letter i := by
  simp [letterAt]

@[simp] theorem letterAt_zero : c.letterAt 0 = c.letter 0 := by simp [letterAt]

@[simp] theorem letterAt_period : c.letterAt (n + 1) = c.letter 0 := by
  simp [letterAt, residue_period]

/-- Total time including the inserted fees. -/
def total : ℝ := turn + ∑ i, c.fee i

/-- The periodic lift with inserted fees; times are relative to the unshifted angle zero,
so the time of marking 0 is half its fee. -/
def timeline : Timeline α := Timeline.insert c.letterAt c.angleAt c.feeAt

theorem timeline_time_add_period (i : ℕ) :
    c.timeline.time (i + (n + 1)) = c.timeline.time i + c.total := by
  have hsum : prefixFee c.feeAt (n + 1) = ∑ i, c.fee i := by
    rw [prefixFee, ← Fin.sum_univ_eq_sum_range]
    simp
  have hfee (j : ℕ) : c.feeAt (j + (n + 1)) = c.feeAt j := by simp [feeAt]
  change c.angleAt (i + (n + 1)) + prefixFee c.feeAt (i + (n + 1)) +
      c.feeAt (i + (n + 1)) / 2 = c.angleAt i + prefixFee c.feeAt i + c.feeAt i / 2 + c.total
  rw [hfee, Nat.add_comm i (n + 1), prefixFee_add, hsum]
  have hq : (fun j => c.feeAt (n + 1 + j)) = c.feeAt := by
    funext j
    rw [Nat.add_comm, hfee]
  rw [hq, Nat.add_comm (n + 1) i]
  simp only [total, angleAt, residue_add_period, Nat.add_div_right i (Nat.succ_pos n),
    Nat.cast_add, Nat.cast_one]
  ring

/-- Distinct indices in the lifted timeline may still represent the same marking. The
extra diagonal hypothesis treats precisely that case. -/
theorem timeline_separatedBy {edge : α → α → Int} (bounds : c.PairBounds edge)
    (lap : c.LapBounds edge) {i j : ℕ} (hij : i < j) :
    c.timeline.SeparatedBy edge i j := by
  apply (Timeline.insert_separatedBy_iff _ _ _ _ _ _).2
  let x := residue n i
  let y := residue n j
  let p := i / (n + 1)
  let q := j / (n + 1)
  change (edge (c.letter x) (c.letter y) : ℝ) ≤
    c.angle y + (q : ℝ) * turn - (c.angle x + (p : ℝ) * turn) + (c.fee x + c.fee y) / 2
  have hpq : p ≤ q := Nat.div_le_div_right hij.le
  have hr : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hdelta := mul_nonneg (sub_nonneg.mpr hr) turn_pos.le
  by_cases hxy : x < y
  · linarith [(bounds hxy).1]
  · have hstrict : p < q := by
      by_contra! hle
      have heq := le_antisymm hpq hle
      have hi : (x : ℕ) + (n + 1) * p = i := Nat.mod_add_div _ _
      have hj : (y : ℕ) + (n + 1) * q = j := Nat.mod_add_div _ _
      have huv : (y : ℕ) ≤ (x : ℕ) := le_of_not_gt hxy
      rw [heq] at hi
      omega
    have hr' : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hstrict
    have hdelta' := mul_nonneg (sub_nonneg.mpr hr') turn_pos.le
    rcases (le_of_not_gt hxy).lt_or_eq with hyx | heq
    · linarith [(bounds hyx).2]
    · rw [heq]
      linarith [lap x]

/-- Sum cyclically adjacent lower bounds. The inserted half fees together charge each
marking's fee exactly once. -/
theorem sum_adjacent_le_total {edge : α → α → Int} (bounds : c.PairBounds edge)
    (lap : c.LapBounds edge) :
    (∑ i ∈ Finset.range (n + 1), (edge (c.letterAt i) (c.letterAt (i + 1)) : ℝ)) ≤ c.total := by
  have hsum : (∑ i ∈ Finset.range (n + 1), (edge (c.letterAt i) (c.letterAt (i + 1)) : ℝ)) ≤
      ∑ i ∈ Finset.range (n + 1), (c.timeline.time (i + 1) - c.timeline.time i) := by
    apply Finset.sum_le_sum
    intro i _
    have h := c.timeline_separatedBy bounds lap (Nat.lt_succ_self i)
    change (edge (c.letterAt i) (c.letterAt (i + 1)) : ℝ) + prefixFee c.feeAt (i + 1) -
      prefixFee c.feeAt (i + 1) ≤ _ at h
    simpa only [add_sub_cancel_right] using h
  have hperiod : c.timeline.time (n + 1) = c.timeline.time 0 + c.total := by
    simpa only [Nat.zero_add] using c.timeline_time_add_period 0
  rwa [Finset.sum_range_sub, hperiod, add_sub_cancel_left] at hsum

/-- In particular, a single uniform adjacent bound times the number of markings fits
within the total time budget. -/
theorem mul_le_total_of_const_pair {d : Int} (bounds : c.PairBounds (fun _ _ => d))
    (lap : c.LapBounds (fun _ _ => d)) : (n + 1 : ℕ) * (d : ℝ) ≤ c.total := by
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    c.sum_adjacent_le_total bounds lap

/-- A valid periodic angular cycle obeying the mean budget yields a recurrence path of
arbitrary depth. The witness is a rotation of the periodic letter sequence. -/
theorem exists_prefix_path {edge : α → α → Int} {cost : α → Int} (mean : Int)
    (bounds : c.PairBounds edge) (lap : c.LapBounds edge) (fees : c.CostBounds cost)
    (budget : c.total ≤ (n + 1 : ℕ) * (mean : ℝ)) :
    ∃ k < n + 1, ∀ d : ℕ,
      let word := fun i => c.letterAt (k + i)
      Timeline.states word edge cost mean (fun a => edge (word 0) a - mean) d (word (d + 1)) ≤ 0 := by
  obtain ⟨k, hk, hmean⟩ := c.timeline.exists_shift_mean mean (Nat.succ_pos n)
    c.timeline_time_add_period budget
  refine ⟨k, hk, fun d => ?_⟩
  exact Timeline.prefix_path (s := c.timeline.shift k) (fun i => fees (residue n (k + i)))
    (fun {_ _} hij => Timeline.shift_separatedBy k
      (c.timeline_separatedBy bounds lap (Nat.add_lt_add_left hij k))) hmean d

/-- Starting state for a fixed-anchor run (the final component is initialized to zero). -/
def anchorInit [DecidableEq α] (edge : α → α → Int) (e a : α) : Int :=
  if a = e then 0 else edge e a

private theorem timeline_angleAt_nonneg (i : ℕ) : 0 ≤ c.angleAt i :=
  add_nonneg (c.angle_nonneg _) (mul_nonneg (Nat.cast_nonneg _) turn_pos.le)

private theorem timeline_separatedBy_firstTurn {edge : α → α → Int} (bounds : c.AnchorBounds edge)
    {i j : ℕ} (hij : i < j) (hj : j ≤ n + 1) (hnotLap : i ≠ 0 ∨ j ≠ n + 1) :
    c.timeline.SeparatedBy edge i j := by
  apply (Timeline.insert_separatedBy_iff _ _ _ _ _ _).2
  let i' : Fin (n + 1) := ⟨i, hij.trans_le hj⟩
  have heq : (i' : ℕ) = i := rfl
  rw [← heq, angleAt_val, feeAt_val, letterAt_val]
  rcases hj.lt_or_eq with hj' | rfl
  · let j' : Fin (n + 1) := ⟨j, hj'⟩
    have heq' : (j' : ℕ) = j := rfl
    rw [← heq', angleAt_val, feeAt_val, letterAt_val]
    exact bounds.1 hij
  · simp only [angleAt_period, feeAt_period, letterAt_period]
    exact bounds.2 (Fin.pos_iff_ne_zero.mpr (fun hi => hnotLap.elim
      (fun h => h (congrArg Fin.val hi)) (fun h => h rfl)))

/-- After processing the `n` noninitial markings of the fixed turn, the terminal
component is a lower bound on the time for the return to the first marking. -/
theorem anchor_end_le_total [DecidableEq α] {edge : α → α → Int} {cost : α → Int}
    (bounds : c.AnchorBounds edge) (fees : c.CostBounds cost) :
    (Timeline.states c.letterAt edge cost 0 (anchorInit edge (c.letter 0)) n (c.letter 0) : ℝ) ≤
      c.total := by
  have hi : c.timeline.StateBound 0 (n + 1) 1 (anchorInit edge (c.letter 0)) := by
    intro i hi hil
    change (anchorInit edge (c.letter 0) (c.letterAt i) : ℝ) ≤ _
    simp only [Int.cast_zero, mul_zero, sub_zero]
    by_cases hletter : c.letterAt i = c.letter 0
    · simp only [anchorInit, hletter, ite_true, Int.cast_zero]
      have hfee (j : ℕ) : 0 ≤ c.feeAt j := c.fee_nonneg _
      change 0 ≤ c.angleAt i + prefixFee c.feeAt i + c.feeAt i / 2 -
        (c.angleAt 0 + prefixFee c.feeAt 0 + c.feeAt 0 / 2) -
        (prefixFee c.feeAt i - prefixFee c.feeAt 1)
      simp only [angleAt_zero, prefixFee_zero, zero_add, prefixFee_succ c.feeAt 0]
      linarith [c.timeline_angleAt_nonneg i, hfee i, hfee 0]
    · simp only [anchorInit, hletter, ite_false]
      have hp := c.timeline_separatedBy_firstTurn bounds (show 0 < i from hi) hil
        (Or.inr (fun h => hletter (h ▸ c.letterAt_period)))
      change (edge (c.letterAt 0) (c.letterAt i) : ℝ) + prefixFee c.feeAt i - prefixFee c.feeAt 1 ≤
        c.timeline.time i - c.timeline.time 0 at hp
      rw [letterAt_zero] at hp
      change (edge (c.letter 0) (c.letterAt i) : ℝ) ≤ c.timeline.time i - c.timeline.time 0 -
        (prefixFee c.feeAt i - prefixFee c.feeAt 1)
      linarith
  have h := (Timeline.states_bound hi (fun {i} _ _ => fees (residue n i))
    (fun {_ _} hi hij hj => c.timeline_separatedBy_firstTurn bounds hij hj (Or.inl (by omega))) n).next le_rfl
  simp only [Int.cast_zero, mul_zero, sub_zero] at h
  change (Timeline.states c.letterAt edge cost 0 (anchorInit edge (c.letter 0)) n
    (c.letterAt (n + 1)) : ℝ) ≤ c.timeline.time (n + 1) - c.timeline.time 0 at h
  have hperiod : c.timeline.time (n + 1) = c.timeline.time 0 + c.total := by
    simpa only [Nat.zero_add] using c.timeline_time_add_period 0
  rw [letterAt_period, hperiod, add_sub_cancel_left] at h
  exact h

end AngleCycle
end
end Packing37
