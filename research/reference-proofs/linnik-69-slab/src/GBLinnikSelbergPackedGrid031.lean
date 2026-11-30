import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock67200_68000 : batchVector 67200 68000 = #v[326, 8989491074, 607663739035245, 304851149727350, 453923550696859, 229811029223109, 502741176989160, 251688387949141, 382787145958450, 189368969219407] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock68000_68800 : batchVector 68000 68800 = #v[324, 8926651742, 610572559041086, 305008752229067, 449532819038407, 224083504914211, 507102778386637, 252773071197596, 377212510489898, 187120040125005] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
