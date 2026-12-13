import Packing37.CaseData
import Packing37.Grid

namespace Packing37.Fixed

theorem CycleCase.check_facts {c : CycleCase} (h : c.check = true) :
    c.core.Valid ∧ valid c.grid = true ∧ covers c.grid c.core.lo c.core.hi = true ∧
      covers c.grid c.outerLo cap = true ∧ c.price < c.mean ∧ c.freeCount ≤ c.minCount ∧
      turn + c.bonus + (c.minCount - c.freeCount) * c.price ≤ c.minCount * c.mean := by
  simp only [CycleCase.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : c.core.Valid := valid_of_check (by tauto) List.mem_cons_self
  tauto

theorem CycleCase.grid_valid {c : CycleCase} (h : c.check = true) {b : Band} (hb : b ∈ c.grid) :
    b.Valid := valid_of_check (c.check_facts h).2.1 hb

theorem CycleCase.cover_core {c : CycleCase} (h : c.check = true) {r : ℝ} (hr : c.core.Contains r) :
    ∃ b ∈ c.grid, b.Contains r := cover_of_covers (c.check_facts h).2.2.1 hr.1 hr.2

theorem CycleCase.cover_outer {c : CycleCase} (h : c.check = true) {r : ℝ}
    (hl : radius c.outerLo ≤ r) (hh : r ≤ radius cap) :
    ∃ b ∈ c.grid, b.Contains r := cover_of_covers (c.check_facts h).2.2.2.1 hl hh

theorem cycle0_check : cycle0.check = true := by decide
theorem cycle1_check : cycle1.check = true := by decide
theorem cycle2_check : cycle2.check = true := by decide
theorem cycle3_check : cycle3.check = true := by decide

theorem cycleCases_check {c : CycleCase} (h : c ∈ cycleCases) : c.check = true := by
  simp only [cycleCases, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [cycle0_check, cycle1_check, cycle2_check, cycle3_check]

theorem upperAnnulus_valid : valid upperAnnulusGrid = true := by decide

theorem upperAnnulus_covers : covers upperAnnulusGrid high cap = true := by decide

theorem upperAnnulus_cover {r : ℝ} (hl : radius high ≤ r) (hh : r ≤ radius cap) :
    ∃ b ∈ upperAnnulusGrid, b.Contains r := cover_of_covers upperAnnulus_covers hl hh

theorem AnchorCase.check_facts {a : AnchorCase} (h : a.check = true) :
    a.anchor.Valid ∧ valid a.grid = true ∧ covers a.grid 850000 low = true ∧
      covers a.grid a.anchor.lo cap = true ∧ a.first < a.last ∧ a.last ≤ a.grid.length ∧
      (∀ o ∈ a.offsets, o.1 ≤ o.2) ∧ covers a.offsetBands 0 a.maxOffset = true := by
  simp only [AnchorCase.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hv : a.anchor.Valid := valid_of_check (by tauto) List.mem_cons_self
  tauto

theorem AnchorCase.grid_valid {a : AnchorCase} (h : a.check = true) {b : Band} (hb : b ∈ a.grid) :
    b.Valid := valid_of_check (a.check_facts h).2.1 hb

theorem AnchorCase.cover_lower {a : AnchorCase} (h : a.check = true) {r : ℝ}
    (hl : radius 850000 ≤ r) (hh : r ≤ radius low) :
    ∃ b ∈ a.grid, b.Contains r := cover_of_covers (a.check_facts h).2.2.1 hl hh

theorem AnchorCase.cover_upper {a : AnchorCase} (h : a.check = true) {r : ℝ}
    (hl : radius a.anchor.lo ≤ r) (hh : r ≤ radius cap) :
    ∃ b ∈ a.grid, b.Contains r := cover_of_covers (a.check_facts h).2.2.2.1 hl hh

theorem AnchorCase.cover_offset {a : AnchorCase} (h : a.check = true) {z : ℝ}
    (hl : 0 ≤ z) (hh : z ≤ a.maxOffset) :
    ∃ o ∈ a.offsets, (o.1 : ℝ) ≤ z ∧ z ≤ o.2 := by
  -- Reuse interval coverage, converting the units before and after.
  have hl' : radius 0 ≤ z / 1000000 := by
    simpa [radius] using div_nonneg hl (by norm_num : (0 : ℝ) ≤ 1000000)
  have hh' : z / 1000000 ≤ radius a.maxOffset := by unfold radius; linarith
  obtain ⟨b, hb, hc⟩ := cover_of_covers (a.check_facts h).2.2.2.2.2.2.2 hl' hh'
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
  obtain ⟨h₁, h₂⟩ := hc
  unfold radius at h₁ h₂
  exact ⟨o, ho, by linarith, by linarith⟩

set_option maxRecDepth 2048 in
private theorem anchorCases_check_all : anchorCases.all AnchorCase.check = true := by decide

theorem anchorCases_check {a : AnchorCase} (ha : a ∈ anchorCases) : a.check = true :=
  List.all_eq_true.mp anchorCases_check_all a ha

private theorem anchorBands_covers : covers (anchorCases.map AnchorCase.anchor) low high = true :=
  by decide

theorem anchorCases_cover {r : ℝ} (hl : radius low ≤ r) (hh : r ≤ radius high) :
    ∃ a ∈ anchorCases, a.anchor.Contains r := by
  obtain ⟨b, hb, hc⟩ := cover_of_covers anchorBands_covers hl hh
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact ⟨a, ha, hc⟩

end Packing37.Fixed
