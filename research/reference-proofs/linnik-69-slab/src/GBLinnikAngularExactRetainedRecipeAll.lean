import GBLinnikAngularExactRetainedRecipeDispatch

open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularExactRetainedCorePure GBLinnikAngularMomentHistogram GBLinnikTableArithmetic
set_option maxHeartbeats 400000

theorem actual_trig_recipe_all {N : ℕ} (i : Fin 104) (hN : 10^20≤N)
    (hC : (2:ℝ)^(manuscriptTable[i.val]!).cell.L ≤ (101/800)*(N:ℝ)) :
    let r := manuscriptTable[i.val]!;
    (∑ q∈trigSet31 r.cell.L, actualQ N r.cell.L r.degree q) ≤ (trigQ31 r.cell.L r.degree : ℝ) := by
  let r := manuscriptTable[i.val]!
  change (2:ℝ)^r.cell.L ≤ (101/800)*(N:ℝ) at hC
  change (∑ q∈trigSet31 r.cell.L, actualQ N r.cell.L r.degree q) ≤ (trigQ31 r.cell.L r.degree : ℝ)
  have hi : (r.cell.L,r.degree)∈recipeKeys := recipe_index_mem i
  obtain ⟨hK,hd⟩ := recipe_key_bounds (r.cell.L,r.degree) hi
  have hR : recipeCheck r.cell.L r.degree (entry31 r.cell.L r.degree).trig :=
    recipeChecked (r.cell.L,r.degree) hi
  exact actual_trig_recipe hN hK hd hC hR (show ((entry31 r.cell.L r.degree).trig:ℚ)/10^12 ≤ trigQ31 r.cell.L r.degree from le_rfl)

end GBLinnikAngularExactRetained
#print axioms GBLinnikAngularExactRetained.actual_trig_recipe_all
