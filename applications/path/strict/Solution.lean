import Spec
namespace Path
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem witness : certificate fA fB fC fD := by
  unfold certificate
  decide +kernel
end Path
