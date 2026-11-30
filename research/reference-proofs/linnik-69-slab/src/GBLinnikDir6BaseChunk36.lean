import GBLinnikDir6BaseFastLean
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_36 : baseShard 36=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_37 : baseShard 37=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_38 : baseShard 38=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_39 : baseShard 39=true := baseShardFast_sound (by decide) (by decide +kernel)
end GBLinnikDir6
