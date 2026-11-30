import GBLinnikDir6BaseFastLean
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_52 : baseShard 52=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_53 : baseShard 53=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_54 : baseShard 54=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_55 : baseShard 55=true := baseShardFast_sound (by decide) (by decide +kernel)
end GBLinnikDir6
