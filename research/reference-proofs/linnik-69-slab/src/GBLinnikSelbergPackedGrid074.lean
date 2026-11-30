import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock135600_136400 : batchVector 135600 136400 = #v[326, 4482221269, 609580411840012, 304380558356983, 450876941480302, 227677430068101, 511982438394315, 255364036612525, 372829232023235, 191200361501462] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock136400_137200 : batchVector 136400 137200 = #v[326, 4509494277, 616898920429684, 304215848493810, 458006139227866, 225929131604157, 511050309754760, 253073528067792, 378014383411456, 186622127562369] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
