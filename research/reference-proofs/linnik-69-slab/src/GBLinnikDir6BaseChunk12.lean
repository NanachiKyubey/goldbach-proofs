import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_12 : baseShard 12=true := by decide +kernel
theorem check_13 : baseShard 13=true := by decide +kernel
theorem check_14 : baseShard 14=true := by decide +kernel
theorem check_15 : baseShard 15=true := by decide +kernel
end GBLinnikDir6
