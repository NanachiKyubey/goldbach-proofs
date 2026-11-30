import GBLinnikShortQ5WeightsCommon
import GBLinnikShortQ5W3Data
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem w3p7_checked : (List.range' 1792 256).map (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 256 T) = w3p7 := by decide +kernel
end GBLinnikShortQ5Weights
