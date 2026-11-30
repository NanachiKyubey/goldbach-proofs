import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock35200_36000 : batchVector 35200 36000 = #v[324, 17055956280, 607215209171277, 304889040284284, 445836276097717, 227048774493563, 503707845940785, 253630449560905, 373407362144222, 190681248132672] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock36000_36800 : batchVector 36000 36800 = #v[323, 16717846579, 608568373474236, 298894418894954, 453248303268351, 224136713045388, 504123598798408, 249102156265642, 377307674938126, 188767671230208] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
