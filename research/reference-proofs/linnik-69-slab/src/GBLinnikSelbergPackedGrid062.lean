import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock116400_117200 : batchVector 116400 117200 = #v[322, 5216254336, 609258206329704, 299569786281475, 450760810366748, 222785287605557, 504944182475429, 246144228096273, 376813637687052, 183985538740070] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock117200_118000 : batchVector 117200 118000 = #v[327, 5217901025, 613620248480490, 302621351307572, 462417125250736, 227401626043539, 503192865816935, 255372975314760, 383788558268528, 189828981613333] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
