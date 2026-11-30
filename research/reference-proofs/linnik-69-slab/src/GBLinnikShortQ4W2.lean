import GBLinnikShortQ4W2Part0
import GBLinnikShortQ4W2Part1
import GBLinnikShortQ4W2Part2
import GBLinnikShortQ4W2Part3
import GBLinnikShortQ4W2Part4
import GBLinnikShortQ4W2Part5
import GBLinnikShortQ4W2Part6
import GBLinnikShortQ4W2Part7
namespace GBLinnikShortQ4Weights
open GBLinnikShortQ4Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 40000 in
theorem w2_checked : (List.range 2048).map (octantWeightUsing a b (tiltOf (2:Fin 3)/3) 256 T) = w2 := by
  have h : List.range' 0 2048 = List.range' 0 256 ++ List.range' 256 256 ++ List.range' 512 256 ++ List.range' 768 256 ++ List.range' 1024 256 ++ List.range' 1280 256 ++ List.range' 1536 256 ++ List.range' 1792 256 := by decide +kernel
  unfold w2
  rw [List.range_eq_range',h]
  simp only [List.map_append, w2p0_checked, w2p1_checked, w2p2_checked, w2p3_checked, w2p4_checked, w2p5_checked, w2p6_checked, w2p7_checked]
end GBLinnikShortQ4Weights
