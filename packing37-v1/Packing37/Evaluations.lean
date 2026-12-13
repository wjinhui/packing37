import Packing37.Eval.Cycle0
import Packing37.Eval.Cycle1
import Packing37.Eval.Cycle2
import Packing37.Eval.Cycle3
import Packing37.Eval.AnchorsFirst
import Packing37.Eval.AnchorsMiddle
import Packing37.Eval.AnchorsLast

namespace Packing37.Fixed

-- Closed evaluations, separated from the proofs of what the checkers certify.
private theorem cycleTests (c : CycleCase) (hc : c ∈ cycleCases) : c.tests = true := by
  simp only [cycleCases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact cycle0_true
  · exact cycle1_true
  · exact cycle2_true
  · exact cycle3_true

private theorem anchorTests (a : AnchorCase) (ha : a ∈ anchorCases) : a.tests = true := by
  have h : anchorCases.all AnchorCase.tests = true := by
    have hTail : (anchorCases.drop 10).all AnchorCase.tests = true := calc
      _ = (((anchorCases.drop 10).take 9) ++ ((anchorCases.drop 10).drop 9)).all AnchorCase.tests :=
        congrArg (fun xs => xs.all AnchorCase.tests) (List.take_append_drop 9 (anchorCases.drop 10)).symm
      _ = true := by rw [List.all_append, anchorTests_middle, anchorTests_last]; rfl
    calc
      _ = ((anchorCases.take 10) ++ (anchorCases.drop 10)).all AnchorCase.tests :=
        congrArg (fun xs => xs.all AnchorCase.tests) (List.take_append_drop 10 anchorCases).symm
      _ = true := by rw [List.all_append, anchorTests_first, hTail]; rfl
  exact List.all_eq_true.mp h a ha

set_option maxHeartbeats 0 in
private theorem upperAnnulus_true : upperAnnulusTests = true := by decide +native

private theorem chargedAnnulus_gap : 20000 ≤ gapBand ⟨splitRadius, cap⟩ ⟨splitRadius, cap⟩ := by
  decide +native

theorem checksValid : ChecksValid :=
  ⟨cycleTests, anchorTests, upperAnnulus_true, chargedAnnulus_gap⟩

end Packing37.Fixed
