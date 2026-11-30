import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock132400_133200 : batchVector 132400 133200 = #v[324, 4581902578, 608472935613911, 299996833612883, 463791242193974, 226586541922874, 510668049683176, 250266511984228, 386650338937077, 189073313015903] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock133200_134000 : batchVector 133200 134000 = #v[324, 4551254975, 608061892663813, 304287683678385, 446181936641004, 227708763303972, 500254649780614, 251605072076439, 369638381873262, 190359096591809] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
