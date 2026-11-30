import GBLinnikShortQ1Weight2Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w2b8 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 8 = true := by decide +kernel
theorem w2b9 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 9 = true := by decide +kernel
theorem w2b10 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 10 = true := by decide +kernel
theorem w2b11 : weightBlock (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) w2 11 = true := by decide +kernel
end GBLinnikShortQ1Weights
