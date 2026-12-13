import Packing37.GridCycle
import Packing37.Outer

namespace Packing37.Fixed

/-- Put an arbitrary marked center at the cut before sorting the other directions. -/
theorem exists_center_cycle {n : ℕ} {p : Fin n → ℂ} (hp : Separated p) (I : Finset (Fin n))
    (root : ↥I) {α : Type*} (letter : ↥I → α) (cost : ℝ → ℝ) (hcost : ∀ r, 0 ≤ cost r) :
    ∃ (m : ℕ) (e : Fin (m + 1) ≃ ↥I) (c : AngleCycle α m),
      m + 1 = I.card ∧ e 0 = root ∧ (∀ i, c.letter i = letter (e i)) ∧
      (∀ i, c.fee i = cost ‖p (e i)‖) ∧
      (∀ ⦃i j⦄, i < j → 1 ≤ sepSq ‖p (e i)‖ ‖p (e j)‖ (c.angle j - c.angle i)) ∧
      c.total = 360000 + ∑ i ∈ I, cost ‖p i‖ := by
  classical
  let m := I.card - 1
  have hm : m + 1 = I.card := by
    have h := Finset.card_pos.mpr ⟨root.val, root.property⟩
    dsimp [m]
    omega
  obtain ⟨θ, hθ, hpolar⟩ := exists_polar_angles p
  let k (i : ↥I) : ℤ := if θ i < θ root then 1 else 0
  let a (i : ↥I) : ℝ := θ i - θ root + (k i : ℝ) * 360000
  have hz : a root = 0 := by simp [a, k]
  have ha (i : ↥I) : 0 ≤ a i ∧ a i ≤ Packing37.turn := by
    have h₁ := hθ i.val
    have h₂ := hθ root.val
    unfold a k Packing37.turn
    split <;> push_cast <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  obtain ⟨e, he, hord⟩ := exists_ordered_angle_equiv (by simpa using hm.symm) root a
    (fun i => by rw [hz]; exact (ha i).1)
  let c : AngleCycle α m := ⟨fun i => a (e i), fun i => cost ‖p (e i)‖, fun i => letter (e i),
    hord, by rw [he, hz], fun i => (ha (e i)).2, fun i => hcost _⟩
  refine ⟨m, e, c, hm, he, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i j hij
    have hd : (e i).val ≠ (e j).val := fun h => hij.ne (e.injective (Subtype.ext h))
    have hp' := hp.one_le_sepSq hpolar hd
    change 1 ≤ sepSq ‖p (e i)‖ ‖p (e j)‖ (a (e j) - a (e i))
    rw [show a (e j) - a (e i) = θ (e j) - θ (e i) + ((k (e j) - k (e i) : ℤ) : ℝ) * 360000 by
      unfold a; push_cast; ring, sepSq_add_int_mul, ← sepSq_neg ‖p (e i)‖ ‖p (e j)‖ (θ (e j) - θ (e i)),
      neg_sub]
    exact hp'
  · unfold AngleCycle.total Packing37.turn
    congr 1
    change ∑ i, cost ‖p (e i)‖ = ∑ i ∈ I, cost ‖p i‖
    rw [show (∑ i, cost ‖p (e i)‖) = ∑ j : ↥I, cost ‖p j‖ from
      Equiv.sum_comp e (fun j : ↥I => cost ‖p j‖)]
    rw [Finset.univ_eq_attach I]
    exact Finset.sum_attach I (fun i => cost ‖p i‖)

lemma bandsOf_exists {bs : List Band} {r : ℝ} (h : ∃ b ∈ bs, b.Contains r) :
    ∃ i : Fin bs.length, ((bandsOf bs).get i).Contains r := by
  obtain ⟨b, hb, hr⟩ := h
  obtain ⟨i, hi, hb'⟩ := List.getElem_of_mem hb
  refine ⟨⟨i, hi⟩, ?_⟩
  simpa [bandsOf, Vector.get, hb'] using hr

lemma bandsOf_mem (bs : List Band) (i : Fin bs.length) : (bandsOf bs).get i ∈ bs := by
  simp [bandsOf, Vector.get]

lemma fee_nonneg (price bonus : ℕ) (r : ℝ) : 0 ≤ fee price bonus r := by
  unfold fee centralFee
  have h := tariff_nonneg r
  split <;> positivity

theorem cycle_impossible_of_grid {n : ℕ} {p : Fin n → ℂ} (hp : Separated p)
    (cc : CycleCase) (ht : cc.tests = true) (hc : cc.check = true) (I : Finset (Fin n))
    (hI : I.Nonempty) (hcap : ∀ i ∈ I, ‖p i‖ ≤ radius cap)
    (hcover : ∀ i ∈ I, ∃ b ∈ cc.grid, b.Contains ‖p i‖)
    (hsum : 360000 + (∑ i ∈ I, fee cc.price cc.bonus ‖p i‖) ≤ (I.card : ℝ) * cc.mean) : False := by
  classical
  obtain ⟨root, hroot⟩ := hI
  have hex (i : ↥I) := bandsOf_exists (hcover i.val i.property)
  choose letter hletter using hex
  obtain ⟨m, e, c, hm, _, hl, hf, hsep, htotal⟩ := exists_center_cycle hp I ⟨root, hroot⟩
    letter (fee cc.price cc.bonus) (fee_nonneg cc.price cc.bonus)
  let bands := bandsOf cc.grid
  let t := gridTable bands cc.price cc.bonus
  have hvalid (i : Fin cc.grid.length) : (bands.get i).Valid := cc.grid_valid hc (bandsOf_mem _ i)
  have hcontain (i : Fin (m + 1)) : (bands.get (c.letter i)).Contains ‖p (e i)‖ := by
    rw [hl]
    exact hletter (e i)
  obtain ⟨hpair, hlap, hfees⟩ := grid_bounds bands cc.price cc.bonus (fun i => ‖p (e i)‖)
    hvalid hcontain (fun i => hcap (e i) (e i).property) (fun i => (hf i).symm) hsep
  have habove := Search.cycle_gt_budget t (Array.finRange cc.grid.length)
    (probes bands (Array.finRange cc.grid.length)) cc.mean cc.depth c ht
    (fun i => Array.mem_iff_getElem.mpr ⟨(c.letter i).val, by simp, by simp⟩) hpair hlap hfees
  rw [htotal] at habove
  push_cast at habove
  have hcard : (m : ℝ) + 1 = I.card := by exact_mod_cast hm
  exact habove.not_ge (by simpa only [hcard] using hsum)

end Packing37.Fixed
