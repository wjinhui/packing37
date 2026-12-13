import Packing37.CheckCore

namespace Packing37.Fixed

set_option maxHeartbeats 0 in
theorem anchorTests_last : ((anchorCases.drop 10).drop 9).all AnchorCase.tests = true := by decide +native

end Packing37.Fixed
