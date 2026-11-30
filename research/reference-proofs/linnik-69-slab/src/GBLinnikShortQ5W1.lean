import GBLinnikShortQ5W1Part0
import GBLinnikShortQ5W1Part1
import GBLinnikShortQ5W1Part2
import GBLinnikShortQ5W1Part3
import GBLinnikShortQ5W1Part4
import GBLinnikShortQ5W1Part5
import GBLinnikShortQ5W1Part6
import GBLinnikShortQ5W1Part7
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 40000 in
theorem w1_checked : (List.range 2048).map (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 256 T) = w1 := by
  have h : List.range' 0 2048 = List.range' 0 256 ++ List.range' 256 256 ++ List.range' 512 256 ++ List.range' 768 256 ++ List.range' 1024 256 ++ List.range' 1280 256 ++ List.range' 1536 256 ++ List.range' 1792 256 := by decide +kernel
  unfold w1
  rw [List.range_eq_range',h]
  simp only [List.map_append, w1p0_checked, w1p1_checked, w1p2_checked, w1p3_checked, w1p4_checked, w1p5_checked, w1p6_checked, w1p7_checked]
end GBLinnikShortQ5Weights
