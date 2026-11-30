import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock19600_20400 : batchVector 19600 20400 = #v[325, 30362323271, 607080123543561, 301096030739606, 455273583303178, 228056067248938, 503093185637157, 256145140909512, 384496513926553, 192471377148931] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock20400_21200 : batchVector 20400 21200 = #v[326, 29130980273, 605982091566008, 311323868392624, 446666977011506, 231248756348240, 496868830085731, 257276872573212, 366812774347226, 192317958483182] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
