import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock200800_201600 : batchVector 200800 201600 = #v[322, 3037273340, 611099083810448, 298789897455689, 450102665438279, 223872353069559, 507211059666773, 247302372152100, 373838867076911, 185020147029957] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock201600_202400 : batchVector 201600 202400 = #v[326, 3057872848, 617708741489051, 303613512338795, 456909482681664, 227866402174093, 511361842013220, 252234711121401, 378698273783700, 188860975372249] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
