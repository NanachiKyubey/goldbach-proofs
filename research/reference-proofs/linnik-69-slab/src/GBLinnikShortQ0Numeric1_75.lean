import GBLinnikShortQ0NumericPilot
namespace GBLinnikShortQ0Numeric
open GBLinnikShortQ0Input
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem total_1_75 : total 75 27 35 38 w10 w11 w12 = 38280732092060585118365494297500613332292156628012 := by
  decide +kernel
end GBLinnikShortQ0Numeric
