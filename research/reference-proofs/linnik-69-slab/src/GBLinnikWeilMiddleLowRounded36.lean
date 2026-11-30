import GBLinnikWeilMiddleLowRoundedCore
namespace GBLinnikWeilMiddleLowRounded
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem verified_row_36 : rowRounded 36 := by decide +kernel
end GBLinnikWeilMiddleLowRounded
