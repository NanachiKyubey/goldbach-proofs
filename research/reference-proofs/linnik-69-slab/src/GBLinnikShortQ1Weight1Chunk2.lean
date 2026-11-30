import GBLinnikShortQ1Weight1Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w1b8 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 8 = true := by decide +kernel
theorem w1b9 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 9 = true := by decide +kernel
theorem w1b10 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 10 = true := by decide +kernel
theorem w1b11 : weightBlock (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) w1 11 = true := by decide +kernel
end GBLinnikShortQ1Weights
