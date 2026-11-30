import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_0 : baseShard 0=true := by decide +kernel
theorem check_1 : baseShard 1=true := by decide +kernel
theorem check_2 : baseShard 2=true := by decide +kernel
theorem check_3 : baseShard 3=true := by decide +kernel
end GBLinnikDir6
