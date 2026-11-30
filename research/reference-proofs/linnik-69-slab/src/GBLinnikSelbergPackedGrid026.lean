import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock59200_60000 : batchVector 59200 60000 = #v[325, 10181476640, 606828996475155, 303286679176834, 458903550541046, 229305328877928, 502905089710435, 249176120701148, 383767707331690, 189933538030160] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock60000_60800 : batchVector 60000 60800 = #v[328, 10064510284, 607864062709594, 307033378133583, 450931687773542, 230714671786596, 518114037776684, 255922045585001, 380800650466780, 192197979038075] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
