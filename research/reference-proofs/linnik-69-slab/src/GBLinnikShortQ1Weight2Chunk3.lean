import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w2b12 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 12 = true := by decide +kernel
theorem w2b13 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 13 = true := by decide +kernel
theorem w2b14 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 14 = true := by decide +kernel
theorem w2b15 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 15 = true := by decide +kernel
end GBLinnikShortQ1Weights
