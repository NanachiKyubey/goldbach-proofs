import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock196000_196800 : batchVector 196000 196800 = #v[324, 3105419722, 609898933548196, 300981345200296, 454134597128126, 227483506617653, 501111957040111, 255287591896857, 376615314806837, 192034967532282] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock196800_197600 : batchVector 196800 197600 = #v[321, 3053274562, 602095525134025, 301098718226400, 443644671420773, 225713805178933, 501918598523620, 250343831863062, 372401142719472, 189877391347323] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
