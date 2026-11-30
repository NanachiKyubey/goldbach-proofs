import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w1b12 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 12 = true := by decide +kernel
theorem w1b13 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 13 = true := by decide +kernel
theorem w1b14 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 14 = true := by decide +kernel
theorem w1b15 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 15 = true := by decide +kernel
end GBLinnikShortQ1Weights
