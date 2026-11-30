import GBLinnikDir6BaseFastLean
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_48 : baseShard 48=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_49 : baseShard 49=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_50 : baseShard 50=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_51 : baseShard 51=true := baseShardFast_sound (by decide) (by decide +kernel)
end GBLinnikDir6
