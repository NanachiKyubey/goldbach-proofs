import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock216800_217600 : batchVector 216800 217600 = #v[323, 2775030235, 602752496534701, 302389961690874, 452722877156772, 226504952122053, 497594634577900, 252329569673025, 374211979957833, 188114988154575] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock217600_218400 : batchVector 217600 218400 = #v[322, 2767008686, 603220711269607, 301673457377953, 451529817993066, 226725956446604, 504606244906994, 253155447097009, 373299143897426, 190878741085152] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
