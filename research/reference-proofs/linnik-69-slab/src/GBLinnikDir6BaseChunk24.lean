import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_24 : baseShard 24=true := by decide +kernel
theorem check_25 : baseShard 25=true := by decide +kernel
theorem check_26 : baseShard 26=true := by decide +kernel
theorem check_27 : baseShard 27=true := by decide +kernel
end GBLinnikDir6
