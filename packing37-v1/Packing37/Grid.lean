import Packing37.Tariff

namespace Packing37.Fixed

lemma radius_mono {x y : ℕ} (h : x ≤ y) : radius x ≤ radius y := by
  unfold radius
  gcongr

lemma radius_nonneg (x : ℕ) : 0 ≤ radius x := by unfold radius; positivity

private lemma splitAt_mono (b : Band) (count : ℕ) {i j : ℕ} (h : i ≤ j) :
    splitAt b count i ≤ splitAt b count j := by
  unfold splitAt
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) _

private lemma splitAt_zero (b : Band) (count : ℕ) : splitAt b count 0 = b.lo := by
  simp [splitAt]

private lemma splitAt_end (b : Band) (hv : b.Valid) {count : ℕ} (hc : 0 < count) :
    splitAt b count count = b.hi := by
  unfold splitAt
  rw [Nat.mul_div_cancel _ hc, Nat.add_sub_of_le hv.2]

private lemma cover_steps (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) {r : ℝ}
    (hl : f 0 ≤ r) (hh : r ≤ f n) : ∃ i < n, f i ≤ r ∧ r ≤ f (i + 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : f n ≤ r
    · exact ⟨n, by omega, h, hh⟩
    · have hn' : n > 0 := by
        by_contra! hz
        have he : n = 0 := by omega
        exact h (he ▸ hl)
      obtain ⟨i, hi, hc⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i, by omega, hc⟩

lemma subdivisions_cover {b : Band} (hv : b.Valid) {count : ℕ} (hc : 0 < count)
    {r : ℝ} (hr : b.Contains r) : ∃ a ∈ subdivisions b count, a.Contains r := by
  have hl : radius (splitAt b count 0) ≤ r := (splitAt_zero ..) ▸ hr.1
  have hu : r ≤ radius (splitAt b count count) := (splitAt_end b hv hc) ▸ hr.2
  obtain ⟨i, hi, h⟩ := cover_steps (fun i => radius (splitAt b count i)) count hc hl hu
  exact ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩

lemma subdivisions_valid {b : Band} (hv : b.Valid) {count : ℕ} {a : Band}
    (ha : a ∈ subdivisions b count) : a.Valid := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  refine ⟨?_, splitAt_mono b count (Nat.le_succ _)⟩
  have h := splitAt_mono b count (Nat.zero_le i)
  rw [splitAt_zero] at h
  exact hv.1.trans_le h

lemma cover_of_reach {bs : List Band} {lo : ℕ} {r : ℝ} (hl : radius lo < r)
    (hh : r ≤ radius (reach bs lo)) : ∃ b ∈ bs, b.Contains r := by
  induction bs generalizing lo with
  | nil => exact (not_lt_of_ge hh hl).elim
  | cons b bs ih =>
    by_cases h : b.lo ≤ lo
    · simp only [reach, ite_eq_left h] at hh
      by_cases hr : r ≤ radius (max b.hi lo)
      · have hu : r ≤ radius b.hi := by
          rcases le_total b.hi lo with h' | h'
          · rw [max_eq_right h'] at hr
            exact (not_lt_of_ge hr hl).elim
          · simpa only [max_eq_left h'] using hr
        exact ⟨b, List.mem_cons_self, (radius_mono h).trans hl.le, hu⟩
      · obtain ⟨a, ha, hc⟩ := ih (not_le.mp hr) hh
        exact ⟨a, List.mem_cons_of_mem _ ha, hc⟩
    · simp only [reach, ite_eq_right h] at hh
      obtain ⟨a, ha, hc⟩ := ih hl hh
      exact ⟨a, List.mem_cons_of_mem _ ha, hc⟩

lemma cover_of_covers {bs : List Band} {lo hi : ℕ} (hc : covers bs lo hi = true)
    {r : ℝ} (hl : radius lo ≤ r) (hh : r ≤ radius hi) : ∃ b ∈ bs, b.Contains r := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
  rcases hl.eq_or_lt with h | h
  · obtain ⟨b, hb, h₁, h₂⟩ := hc.1
    exact ⟨b, hb, by rw [← h]; exact radius_mono h₁, by rw [← h]; exact radius_mono h₂⟩
  · exact cover_of_reach h (hh.trans (radius_mono hc.2))

lemma valid_of_check {bs : List Band} (h : valid bs = true) {b : Band} (hb : b ∈ bs) : b.Valid := by
  simpa [Band.Valid] using (List.all_eq_true.mp h b hb)

lemma pieces_valid {b a : Band} (hv : b.Valid) (ha : a ∈ pieces b) : a.Valid :=
  subdivisions_valid hv ha

lemma pieces_cover {b : Band} (hv : b.Valid) {r : ℝ} (hr : b.Contains r) :
    ∃ a ∈ pieces b, a.Contains r := by
  apply subdivisions_cover hv _ hr
  split <;> decide

/-- The extra fee applies only to the partition interval for the innermost point. -/
noncomputable def centralFee (r : ℝ) (bonus : ℕ) : ℝ :=
  if r ≤ radius 300000 then bonus else 0

noncomputable def fee (price bonus : ℕ) (r : ℝ) : ℝ := price * tariff r + centralFee r bonus

lemma pieceFee_sound {a : Band} {r : ℝ} (h : a.Contains r) (hr : r ≤ radius cap)
    (price bonus : ℕ) : (pieceFee a price bonus : ℝ) ≤ fee price bonus r := by
  unfold fee pieceFee
  push_cast
  apply add_le_add (baseFee_sound h.1 hr)
  split
  · rename_i hh
    have hh' := h.2.trans (radius_mono hh)
    simp [centralFee, hh']
  · unfold centralFee
    split <;> positivity

private lemma foldl_lower {α : Type} (xs : List α) (f : ℕ → α → ℕ)
    (hf : ∀ m a, f m a ≤ m) (init : ℕ) : xs.foldl f init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih _).trans (hf _ _)

private lemma foldl_le {α : Type} (xs : List α) (f : ℕ → α → ℕ)
    (hf : ∀ m a, f m a ≤ m) (init : ℕ) (x : α) (hx : x ∈ xs) {v : ℕ}
    (hv : ∀ m, f m x ≤ v) : xs.foldl f init ≤ v := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (foldl_lower xs f hf _).trans (hv _)
    · exact ih _ hx

lemma bandCost_sound {b : Band} (hv : b.Valid) {r : ℝ} (h : b.Contains r) (hr : r ≤ radius cap)
    (price bonus : ℕ) : (bandCost b price bonus : ℝ) ≤ fee price bonus r := by
  obtain ⟨a, ha, hc⟩ := pieces_cover hv h
  have hp := pieceFee_sound hc hr price bonus
  have hle : bandCost b price bonus ≤ pieceFee a price bonus :=
    foldl_le _ _ (fun _ _ => min_le_left ..) _ _ ha (fun _ => min_le_right ..)
  exact (by exact_mod_cast hle : (bandCost b price bonus : ℝ) ≤ pieceFee a price bonus).trans hp

lemma bandEdge_sound {b c : Band} (hv : b.Valid) (hw : c.Valid) {r s : ℝ}
    (h : b.Contains r) (h' : c.Contains s) (hr : r ≤ radius cap) (hs : s ≤ radius cap)
    (price bonus : ℕ) {angle : ℝ} (ha : 0 ≤ angle)
    (hsep : 1 ≤ sepSq r s angle ∨ 360000 ≤ angle) :
    (bandEdge b c price bonus : ℝ) ≤ angle + (fee price bonus r + fee price bonus s) / 2 := by
  obtain ⟨a, ha', hc⟩ := pieces_cover hv h
  obtain ⟨a', ha'', hc'⟩ := pieces_cover hw h'
  have h₁ := pieceFee_sound hc hr price bonus
  have h₂ := pieceFee_sound hc' hs price bonus
  have hg : (gapBand a a' : ℝ) ≤ angle := by
    rcases hsep with hsep | hsep
    · exact gapBand_sound (pieces_valid hv ha') (pieces_valid hw ha'') hc hc' angle ha hsep
    · exact (by exact_mod_cast gapBand_le_turn a a' : (gapBand a a' : ℝ) ≤ 360000).trans hsep
  have hle : bandEdge b c price bonus ≤ weightedGap a a' price bonus :=
    foldl_le _ _ (fun _ _ => foldl_lower _ _ (fun _ _ => min_le_left ..) _) _ _ ha'
      (fun m => foldl_le _ _ (fun _ _ => min_le_left ..) m _ ha'' (fun _ => min_le_right ..))
  apply (show (bandEdge b c price bonus : ℝ) ≤ weightedGap a a' price bonus by exact_mod_cast hle).trans
  have hf : (((pieceFee a price bonus + pieceFee a' price bonus) / 2 : ℕ) : ℝ) * 2 ≤
      (pieceFee a price bonus : ℝ) + (pieceFee a' price bonus : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (pieceFee a price bonus + pieceFee a' price bonus) 2
  unfold weightedGap
  push_cast
  linarith

end Packing37.Fixed
