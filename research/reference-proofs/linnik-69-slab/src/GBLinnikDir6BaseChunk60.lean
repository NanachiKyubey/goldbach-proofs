import GBLinnikDir6BaseFastLean
namespace GBLinnikDir6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem check_60 : baseShard 60=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_61 : baseShard 61=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_62 : baseShard 62=true := baseShardFast_sound (by decide) (by decide +kernel)
theorem check_63 : baseShard 63=true := baseShardFast_sound (by decide) (by decide +kernel)
end GBLinnikDir6
