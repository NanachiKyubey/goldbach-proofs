import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock111600_112400 : batchVector 111600 112400 = #v[324, 5451488851, 610575415134362, 302757863332480, 449644477778505, 227480395767183, 506177460185867, 252434599052002, 380149394690403, 189298014833795] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock112400_113200 : batchVector 112400 113200 = #v[321, 5280511318, 595642272775018, 302873499455081, 446121703013475, 224920629379520, 495071560281550, 251445022853044, 365881972715054, 185874986824381] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
