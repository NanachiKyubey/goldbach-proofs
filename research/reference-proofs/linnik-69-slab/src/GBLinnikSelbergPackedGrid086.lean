import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock154400_155200 : batchVector 154400 155200 = #v[320, 3815889772, 590697929927485, 301131618563598, 448928030041420, 223689275263388, 502526613101967, 251118017456690, 381163866337177, 187073296985038] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock155200_156000 : batchVector 155200 156000 = #v[326, 3954691954, 615353728096599, 303417890066350, 454282245526166, 229080277502510, 508077990512986, 251585974156352, 375425658232315, 191648592954717] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
