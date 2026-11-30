import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock52800_53600 : batchVector 52800 53600 = #v[323, 11459000984, 609611959393216, 300000479442595, 454305232763315, 228197819225241, 501378692501228, 245605394409993, 375328619601315, 189003830398621] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock53600_54400 : batchVector 53600 54400 = #v[325, 11251995723, 607640755339720, 304064399433008, 457842080389681, 226188649375508, 508213386800835, 251224950769939, 379598210220802, 185596896613309] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
