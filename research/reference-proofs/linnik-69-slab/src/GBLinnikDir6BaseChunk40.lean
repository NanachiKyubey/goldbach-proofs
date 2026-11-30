import GBLinnikDir6BaseFastLean
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_40 : baseShard 40=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_41 : baseShard 41=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_42 : baseShard 42=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_43 : baseShard 43=true := baseShardFast_sound (by decide) (by decide +kernel)
end GBLinnikDir6
