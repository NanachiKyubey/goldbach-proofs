import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_4 : baseShard 4=true := by decide +kernel
theorem check_5 : baseShard 5=true := by decide +kernel
theorem check_6 : baseShard 6=true := by decide +kernel
theorem check_7 : baseShard 7=true := by decide +kernel
end GBLinnikDir6
