import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_20 : baseShard 20=true := by decide +kernel
theorem check_21 : baseShard 21=true := by decide +kernel
theorem check_22 : baseShard 22=true := by decide +kernel
theorem check_23 : baseShard 23=true := by decide +kernel
end GBLinnikDir6
