import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock60800_61600 : batchVector 60800 61600 = #v[324, 9919169650, 607041349113824, 303792635029595, 457021286414406, 226954311571866, 501406769456488, 251446655308581, 374894892634166, 189225450189821] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock61600_62400 : batchVector 61600 62400 = #v[328, 10014791509, 620922539387427, 300729979821091, 463685813590175, 230527777067317, 511055670337929, 253486076032934, 386527816588936, 193582041875903] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
