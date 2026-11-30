import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock178400_179200 : batchVector 178400 179200 = #v[326, 3373780752, 603195897134303, 307402596478018, 453034464005346, 227017215825226, 505484632209642, 258134328100207, 378022799876304, 192047561632745] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock179200_180000 : batchVector 179200 180000 = #v[323, 3416674416, 613618012036900, 299158254976829, 457141601911724, 222532357607355, 510013497084257, 251775945201290, 378728890228636, 185551323392395] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
