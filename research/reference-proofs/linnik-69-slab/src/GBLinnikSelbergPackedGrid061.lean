import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock114800_115600 : batchVector 114800 115600 = #v[322, 5218457237, 601168428418262, 303404856269612, 449854225419848, 224281513010302, 500851987701666, 250090530230810, 372745275617257, 187161892497377] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock115600_116400 : batchVector 115600 116400 = #v[324, 5158840406, 598442513390756, 305311876878633, 443280595751581, 232707620707632, 505203480341121, 254306251214943, 368935007738682, 193582724367689] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
