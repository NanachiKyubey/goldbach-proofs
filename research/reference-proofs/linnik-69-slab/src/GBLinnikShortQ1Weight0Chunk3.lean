import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w0b12 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 12 = true := by decide +kernel
theorem w0b13 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 13 = true := by decide +kernel
theorem w0b14 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 14 = true := by decide +kernel
theorem w0b15 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 15 = true := by decide +kernel
end GBLinnikShortQ1Weights
