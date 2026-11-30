import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_8 : baseShard 8=true := by decide +kernel
theorem check_9 : baseShard 9=true := by decide +kernel
theorem check_10 : baseShard 10=true := by decide +kernel
theorem check_11 : baseShard 11=true := by decide +kernel
end GBLinnikDir6
