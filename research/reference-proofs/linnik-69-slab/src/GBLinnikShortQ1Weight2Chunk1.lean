import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w2b4 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 4 = true := by decide +kernel
theorem w2b5 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 5 = true := by decide +kernel
theorem w2b6 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 6 = true := by decide +kernel
theorem w2b7 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 7 = true := by decide +kernel
end GBLinnikShortQ1Weights
