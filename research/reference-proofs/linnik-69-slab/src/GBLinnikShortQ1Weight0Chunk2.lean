import GBLinnikShortQ1Weight0Data
import GBLinnikShortQ1WeightChunks
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem w0b8 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 8 = true := by decide +kernel
theorem w0b9 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 9 = true := by decide +kernel
theorem w0b10 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 10 = true := by decide +kernel
theorem w0b11 : weightBlock (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) w0 11 = true := by decide +kernel
end GBLinnikShortQ1Weights
