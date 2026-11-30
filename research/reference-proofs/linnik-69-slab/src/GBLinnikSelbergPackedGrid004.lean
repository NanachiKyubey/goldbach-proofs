import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock24000_24800 : batchVector 24000 24800 = #v[322, 24963436446, 608993141748959, 296930704063156, 451742796796604, 223025390775598, 509697036419911, 248494209514623, 379651723217376, 187671647907467] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock24800_25600 : batchVector 24800 25600 = #v[325, 24135987215, 608273833518093, 304928816126649, 459226782574593, 228582182014315, 497650888427870, 253315738996032, 375246275163216, 189493893426728] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
