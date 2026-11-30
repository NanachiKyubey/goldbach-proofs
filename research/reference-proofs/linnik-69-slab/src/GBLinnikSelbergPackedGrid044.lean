import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock88000_88800 : batchVector 88000 88800 = #v[326, 6863535123, 606750578582767, 304826924953084, 461471848420058, 229290062763840, 515161116327264, 253012540787503, 389659898204716, 190236464234596] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock88800_89600 : batchVector 88800 89600 = #v[324, 6808061177, 607278339472925, 301831453225174, 451769481528042, 226102384353503, 502436967985379, 250817919103076, 373725155324218, 186764682376522] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
