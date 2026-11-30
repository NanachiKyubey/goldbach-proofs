import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w0b4 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 4 = true := by decide +kernel
theorem w0b5 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 5 = true := by decide +kernel
theorem w0b6 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 6 = true := by decide +kernel
theorem w0b7 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 7 = true := by decide +kernel
end GBLinnikShortQ1Weights
