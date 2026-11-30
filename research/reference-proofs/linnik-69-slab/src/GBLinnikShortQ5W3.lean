import GBLinnikShortQ5W3Part0
import GBLinnikShortQ5W3Part1
import GBLinnikShortQ5W3Part2
import GBLinnikShortQ5W3Part3
import GBLinnikShortQ5W3Part4
import GBLinnikShortQ5W3Part5
import GBLinnikShortQ5W3Part6
import GBLinnikShortQ5W3Part7
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 40000 in
theorem w3_checked : (List.range 2048).map (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 256 T) = w3 := by
  have h : List.range' 0 2048 = List.range' 0 256 ++ List.range' 256 256 ++ List.range' 512 256 ++ List.range' 768 256 ++ List.range' 1024 256 ++ List.range' 1280 256 ++ List.range' 1536 256 ++ List.range' 1792 256 := by decide +kernel
  unfold w3
  rw [List.range_eq_range',h]
  simp only [List.map_append, w3p0_checked, w3p1_checked, w3p2_checked, w3p3_checked, w3p4_checked, w3p5_checked, w3p6_checked, w3p7_checked]
end GBLinnikShortQ5Weights
