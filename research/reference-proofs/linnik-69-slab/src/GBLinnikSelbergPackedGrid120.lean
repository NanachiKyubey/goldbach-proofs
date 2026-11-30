import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock208800_209600 : batchVector 208800 209600 = #v[323, 2884190107, 603382275138987, 303536070065352, 443494596096415, 228625076293690, 502632543492617, 254458919042477, 370550551039491, 191695431862811] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock209600_210400 : batchVector 209600 210400 = #v[325, 2924167478, 614094673672903, 301581052156640, 461360998193768, 225145205918287, 506451447565224, 251610777998169, 387304648250225, 187740783362568] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
