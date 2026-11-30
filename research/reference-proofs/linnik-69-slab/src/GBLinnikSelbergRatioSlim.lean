import GBLinnikSelbergPackedGridSlim
import GBLinnikSelbergRatioNumerals
open GBLinnikSelbergFiniteReference GBLinnikSelbergWeighted
namespace GBLinnikSelbergRatioSlim
theorem ratioRow18000 : RatioRows scale 18000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix18000 GBLinnikSelbergRatioNumerals.literal18000
theorem ratioRow24000 : RatioRows scale 24000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix24000 GBLinnikSelbergRatioNumerals.literal24000
theorem ratioRow32000 : RatioRows scale 32000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix32000 GBLinnikSelbergRatioNumerals.literal32000
theorem ratioRow44000 : RatioRows scale 44000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix44000 GBLinnikSelbergRatioNumerals.literal44000
theorem ratioRow60000 : RatioRows scale 60000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix60000 GBLinnikSelbergRatioNumerals.literal60000
theorem ratioRow90000 : RatioRows scale 90000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix90000 GBLinnikSelbergRatioNumerals.literal90000
theorem ratioRow140000 : RatioRows scale 140000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix140000 GBLinnikSelbergRatioNumerals.literal140000
theorem ratioRow220000 : RatioRows scale 220000 :=
  ratioRows_of_vector (by decide) GBLinnikSelbergPackedGridSlim.selbergPrefix220000 GBLinnikSelbergRatioNumerals.literal220000

theorem ratioRows {z : ℕ} (hz : z ∈ ([18000, 24000, 32000, 44000, 60000, 90000, 140000, 220000] : List ℕ)) : RatioRows scale z := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ratioRow18000
  · exact ratioRow24000
  · exact ratioRow32000
  · exact ratioRow44000
  · exact ratioRow60000
  · exact ratioRow90000
  · exact ratioRow140000
  · exact ratioRow220000
end GBLinnikSelbergRatioSlim
#print axioms GBLinnikSelbergRatioSlim.ratioRows
