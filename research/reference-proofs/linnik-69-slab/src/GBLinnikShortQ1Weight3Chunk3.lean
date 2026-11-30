import GBLinnikShortQ1Weight3Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w3b12 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 12 = true := by decide +kernel
theorem w3b13 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 13 = true := by decide +kernel
theorem w3b14 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 14 = true := by decide +kernel
theorem w3b15 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 15 = true := by decide +kernel
end GBLinnikShortQ1Weights
