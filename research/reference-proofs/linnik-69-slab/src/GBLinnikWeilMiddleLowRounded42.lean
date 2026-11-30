import GBLinnikWeilMiddleLowRoundedCore
namespace GBLinnikWeilMiddleLowRounded
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_42 : rowRounded 42 := by decide +kernel
end GBLinnikWeilMiddleLowRounded
