import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock134000_134800 : batchVector 134000 134800 = #v[322, 4444621786, 597350748179078, 303240893672186, 454273145476256, 222909964356436, 493798933747232, 253829553320842, 384212668884505, 185957089296292] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock134800_135600 : batchVector 134800 135600 = #v[323, 4453762580, 602149933148311, 299065229636918, 457219052897318, 227302674149235, 501844094629941, 252875126194495, 380765133138455, 190942750322779] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
