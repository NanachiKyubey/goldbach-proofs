import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w2b0 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 0 = true := by decide +kernel
theorem w2b1 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 1 = true := by decide +kernel
theorem w2b2 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 2 = true := by decide +kernel
theorem w2b3 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 3 = true := by decide +kernel
end GBLinnikShortQ1Weights
