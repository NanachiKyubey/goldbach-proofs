import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_16 : baseShard 16=true := by decide +kernel
theorem check_17 : baseShard 17=true := by decide +kernel
theorem check_18 : baseShard 18=true := by decide +kernel
theorem check_19 : baseShard 19=true := by decide +kernel
end GBLinnikDir6
