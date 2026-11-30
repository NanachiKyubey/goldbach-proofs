import GBLinnikDir6BaseShards
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_32 : baseShard 32=true := by decide +kernel
theorem check_33 : baseShard 33=true := by decide +kernel
theorem check_34 : baseShard 34=true := by decide +kernel
theorem check_35 : baseShard 35=true := by decide +kernel
end GBLinnikDir6
