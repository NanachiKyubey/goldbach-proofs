import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock137200_138000 : batchVector 137200 138000 = #v[324, 4377450301, 602359955714350, 303140401114424, 452110927993586, 230145027903310, 498525503433055, 253895774210239, 373264783953319, 190438128194587] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock138000_138800 : batchVector 138000 138800 = #v[326, 4385373016, 606919575269141, 303249043741800, 458024965955435, 226787506099229, 509510744093528, 251089626543915, 389844750975271, 189835460775002] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
