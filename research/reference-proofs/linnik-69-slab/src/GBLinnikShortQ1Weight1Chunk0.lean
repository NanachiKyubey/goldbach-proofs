import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w1b0 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 0 = true := by decide +kernel
theorem w1b1 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 1 = true := by decide +kernel
theorem w1b2 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 2 = true := by decide +kernel
theorem w1b3 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 3 = true := by decide +kernel
end GBLinnikShortQ1Weights
