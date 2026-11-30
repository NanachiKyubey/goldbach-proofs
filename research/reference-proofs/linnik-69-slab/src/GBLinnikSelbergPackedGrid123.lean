import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock213600_214400 : batchVector 213600 214400 = #v[324, 2821349853, 603759021335450, 301838726259141, 447740941619821, 225309837886330, 508865599727342, 253124155298126, 383097673028136, 191459074948741] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock214400_215200 : batchVector 214400 215200 = #v[327, 2832418114, 608395938811777, 305697493221873, 464265365025343, 228221514981772, 509887196625810, 255678756967803, 383463945998553, 188067190009484] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
