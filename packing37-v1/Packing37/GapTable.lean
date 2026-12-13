module

public import Packing37.FixedCos
public import Packing37.Polar

@[expose] public section

namespace Packing37.Fixed

/-- Radius endpoints are in millionths of the minimum separation. -/
noncomputable def radius (x : ℕ) : ℝ := (x : ℝ) / 1000000

def Band.Contains (b : Band) (r : ℝ) : Prop := radius b.lo ≤ r ∧ r ≤ radius b.hi

def Band.Valid (b : Band) : Prop := 0 < b.lo ∧ b.lo ≤ b.hi

private theorem bisect_sound {ok : ℕ → Bool} (fuel lo hi : ℕ) (hlt : lo < hi)
    (hlo : lo = 0 ∨ ok lo = true) :
    bisect ok fuel lo hi < hi ∧ (bisect ok fuel lo hi = 0 ∨ ok (bisect ok fuel lo hi) = true) := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hlt, hlo⟩
  | succ fuel ih =>
    rw [bisect]
    split
    · exact ⟨hlt, hlo⟩
    · rename_i h
      dsimp only
      split
      · exact ih _ _ (by omega) (Or.inr (by assumption))
      · have hc := ih lo ((lo + hi) / 2) (by omega) hlo
        exact ⟨hc.1.trans (by omega), hc.2⟩

lemma gapPoint_le_turn (x y : ℕ) : gapPoint x y ≤ turn := by
  unfold gapPoint
  split
  · exact le_rfl
  split
  · decide
  · have h := (bisect_sound (ok := fun d => decide
      ((sq x + sq y - sq one) * scale ≤ 2 * (x : ℤ) * y * cosAt d))
      18 0 180001 (by decide) (Or.inl rfl)).1
    exact (Nat.le_of_lt_succ h).trans (by decide)

private lemma sepSq_le_one_of_test {x y d : ℕ} (hd : d ≤ 180000)
    (h : (sq x + sq y - sq one) * scale ≤ 2 * (x : ℤ) * y * cosAt d) :
    sepSq (radius x) (radius y) d ≤ 1 := by
  have hl := cosAt_sound d hd
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hs' : (cosAt d : ℝ) ≤ Real.cos ((d : ℝ) * Real.pi / 180000) * (scale : ℝ) :=
    (div_le_iff₀ hs).1 hl
  have h' : ((x : ℝ) * x + (y : ℝ) * y - (one : ℝ) * one) * (scale : ℝ) ≤
      2 * (x : ℝ) * y * (cosAt d : ℝ) := by
    unfold sq at h
    exact_mod_cast h
  have hc := h'.trans (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2 * (x : ℝ) * y))
  norm_num [scale, one] at hc
  unfold sepSq radius
  linarith only [hc]

lemma gapPoint_sound {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Gap (radius x) (radius y) (gapPoint x y) := by
  have hx' : 0 < radius x := by unfold radius; positivity
  have hy' : 0 < radius y := by unfold radius; positivity
  unfold gapPoint
  split
  · rename_i h
    apply gap_of_sum_lt_one hx'.le hy'.le
    have h' : (x : ℝ) + (y : ℝ) < (one : ℝ) := by exact_mod_cast h
    norm_num [one] at h'
    unfold radius
    linarith
  split
  · exact fun a ha _ => by simpa using ha
  · let ok := fun d => decide ((sq x + sq y - sq one) * scale ≤ 2 * (x : ℤ) * y * cosAt d)
    let k := bisect ok 18 0 180001
    change Gap (radius x) (radius y) (k : ℝ)
    have hs := bisect_sound (ok := ok) 18 0 180001 (by decide) (Or.inl rfl)
    rcases hs.2 with h | h
    · change k = 0 at h
      rw [h]
      exact fun a ha _ => by simpa using ha
    · apply gap_of_sepSq_le_one hx' hy'
      · exact_mod_cast Nat.le_of_lt_succ hs.1
      · apply sepSq_le_one_of_test (Nat.le_of_lt_succ hs.1)
        exact of_decide_eq_true h

lemma gapBand_le_turn (x y : Band) : gapBand x y ≤ turn :=
  (min_le_left ..).trans ((min_le_left ..).trans (gapPoint_le_turn ..))

lemma gapBand_sound {x y : Band} (hx : x.Valid) (hy : y.Valid)
    {r s : ℝ} (hr : x.Contains r) (hs : y.Contains s) : Gap r s (gapBand x y) := by
  intro a ha hsep
  by_contra! h
  have hcorner := sepSq_le_max_corners hr.1 hr.2 hs.1 hs.2 a
  have hx' : 0 < x.hi := hx.1.trans_le hx.2
  have hy' : 0 < y.hi := hy.1.trans_le hy.2
  have hlt (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (h' : gapBand x y ≤ gapPoint u v) :
      sepSq (radius u) (radius v) a < 1 := by
    by_contra! hh
    have hb := gapPoint_sound hu hv a ha hh
    have hc : (gapBand x y : ℝ) ≤ gapPoint u v := by exact_mod_cast h'
    linarith
  have hl₁ := hlt x.lo y.lo hx.1 hy.1 ((min_le_left ..).trans (min_le_left ..))
  have hl₂ := hlt x.lo y.hi hx.1 hy' ((min_le_left ..).trans (min_le_right ..))
  have hl₃ := hlt x.hi y.lo hx' hy.1 ((min_le_right ..).trans (min_le_left ..))
  have hl₄ := hlt x.hi y.hi hx' hy' ((min_le_right ..).trans (min_le_right ..))
  exact (not_lt_of_ge (hsep.trans hcorner)) (max_lt (max_lt hl₁ hl₂) (max_lt hl₃ hl₄))

end Packing37.Fixed
