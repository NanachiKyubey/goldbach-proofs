import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w0b0 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 0 = true := by decide +kernel
theorem w0b1 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 1 = true := by decide +kernel
theorem w0b2 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 2 = true := by decide +kernel
theorem w0b3 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 3 = true := by decide +kernel
end GBLinnikShortQ1Weights
