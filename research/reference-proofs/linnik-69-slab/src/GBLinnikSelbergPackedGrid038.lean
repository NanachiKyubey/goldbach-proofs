import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock78400_79200 : batchVector 78400 79200 = #v[325, 7635147908, 601633595818939, 304568855683319, 455620577617491, 228602709728631, 510138101635605, 255321317851463, 381154709681088, 189366106554920] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock79200_80000 : batchVector 79200 80000 = #v[323, 7628667255, 607239780026636, 300935992889730, 452666643124992, 225994682960035, 504994255964857, 248659972450111, 378907297033232, 188167852121283] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
