import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock21200_22000 : batchVector 21200 22000 = #v[327, 28289811391, 611035455539698, 307920794192129, 458545484828189, 227863275244758, 513084089735011, 254794660358892, 382400181346262, 186981112231013] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock22000_22800 : batchVector 22000 22800 = #v[322, 27012209129, 605078597897146, 298313793643547, 454621066314089, 224281344165992, 506747430844366, 247990296524493, 378466928320190, 189067890459885] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
