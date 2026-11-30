import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock94000_94800 : batchVector 94000 94800 = #v[323, 6381094307, 602412769728871, 307095764436176, 438961634201648, 227502705522390, 503109958573809, 255234751505746, 370151785931137, 189853173995028] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock94800_95600 : batchVector 94800 95600 = #v[323, 6298889882, 599658811870792, 301623083012524, 450948556498566, 228221533777684, 504197926218578, 248560095792920, 377945274583779, 190600680682247] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
