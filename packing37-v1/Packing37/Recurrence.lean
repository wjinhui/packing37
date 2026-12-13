module

public import Lean

@[expose] public section

namespace Packing37

/-- The earliest-time lower bound after adding letter `j`. A positive `mean` is the
amount subtracted after each step of a periodic-prefix check. -/
def step (edge : α → α → Int) (cost : α → Int) (mean : Int) (j : α) (v : α → Int)
    (a : α) : Int :=
  max (v a + cost j) (v j + edge j a) - mean

theorem step_mono (edge : α → α → Int) (cost : α → Int) (mean : Int) (j : α)
    {v w : α → Int} (h : ∀ a, v a ≤ w a) (a : α) :
    step edge cost mean j v a ≤ step edge cost mean j w a := by
  have ha := h a
  have hj := h j
  simp only [step, Int.max_def]
  split <;> split <;> omega

theorem cutoff_sound (edge : α → α → Int) (cost : α → Int) (mean : Int) (j : α)
    {x w : α → Int} {cut : Int} (hx : ∀ a, x a + mean ≤ cut + edge j a) (hw : cut ≤ w j)
    (a : α) : x a ≤ step edge cost mean j w a := by
  have ha := hx a
  simp only [step, Int.max_def]
  split <;> omega

end Packing37
