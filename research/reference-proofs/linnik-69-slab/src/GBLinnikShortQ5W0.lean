import GBLinnikShortQ5W0Part0
import GBLinnikShortQ5W0Part1
import GBLinnikShortQ5W0Part2
import GBLinnikShortQ5W0Part3
import GBLinnikShortQ5W0Part4
import GBLinnikShortQ5W0Part5
import GBLinnikShortQ5W0Part6
import GBLinnikShortQ5W0Part7
namespace GBLinnikShortQ5Weights
open GBLinnikShortQ5Core GBLinnikGateFree.Octant GBLinnikOctantCache2048
set_option maxRecDepth 40000 in
theorem w0_checked : (List.range 2048).map (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 256 T) = w0 := by
  have h : List.range' 0 2048 = List.range' 0 256 ++ List.range' 256 256 ++ List.range' 512 256 ++ List.range' 768 256 ++ List.range' 1024 256 ++ List.range' 1280 256 ++ List.range' 1536 256 ++ List.range' 1792 256 := by decide +kernel
  unfold w0
  rw [List.range_eq_range',h]
  simp only [List.map_append, w0p0_checked, w0p1_checked, w0p2_checked, w0p3_checked, w0p4_checked, w0p5_checked, w0p6_checked, w0p7_checked]
end GBLinnikShortQ5Weights
