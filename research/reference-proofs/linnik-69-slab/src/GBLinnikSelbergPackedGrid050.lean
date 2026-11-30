import GBLinnikSelbergPackedKernel
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergPackedGrid
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem selbergBlock97200_98000 : batchVector 97200 98000 = #v[324, 6213701733, 606422479605638, 299964729163535, 458585518204156, 228827343402043, 509566706562957, 253649777822203, 375749864971746, 189517409389860] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
theorem selbergBlock98000_98800 : batchVector 98000 98800 = #v[325, 6085295439, 598801931977820, 304340263547093, 455334599080314, 229903390297825, 507429937217177, 255330029750720, 380541501897119, 190457080816867] := by
  apply vector_of_packed_eq (by decide) (by decide)
  · decide +kernel
  · decide +kernel
end GBLinnikSelbergPackedGrid
