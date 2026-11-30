import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w1b4 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 4 = true := by decide +kernel
theorem w1b5 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 5 = true := by decide +kernel
theorem w1b6 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 6 = true := by decide +kernel
theorem w1b7 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 7 = true := by decide +kernel
end GBLinnikShortQ1Weights
