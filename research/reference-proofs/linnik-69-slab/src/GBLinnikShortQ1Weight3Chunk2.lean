import GBLinnikShortQ1Weight3Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w3b8 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 8 = true := by decide +kernel
theorem w3b9 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 9 = true := by decide +kernel
theorem w3b10 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 10 = true := by decide +kernel
theorem w3b11 : weightBlock (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) w3 11 = true := by decide +kernel
end GBLinnikShortQ1Weights
