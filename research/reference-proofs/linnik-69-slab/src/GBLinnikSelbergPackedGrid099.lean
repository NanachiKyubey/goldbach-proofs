import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock175200_176000 : batchVector 175200 176000 = #v[322, 3431442633, 602534902009983, 302952945562324, 447037931122981, 225760568218774, 505503149322206, 249045764722169, 371751505270472, 186590315893551] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock176000_176800 : batchVector 176000 176800 = #v[322, 3342001695, 589526759158121, 301159999627024, 450316093352170, 228271842677138, 497346148498078, 256988835950242, 373170086009735, 191252653209982] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
