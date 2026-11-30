import GBLinnikAngularExactRetainedCoreQ31
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed GBLinnikAngularMomentHistogram
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open GBLinnikTableArithmetic
def recipeKeys : Finset (ℕ×ℕ) := {(71, 9), (72, 9), (73, 9), (74, 9), (75, 9), (76, 9), (77, 9), (78, 9), (79, 9), (80, 9), (81, 9), (82, 9), (83, 9), (84, 9), (85, 9), (86, 9), (87, 9), (88, 9), (89, 9), (90, 9), (91, 9), (92, 9), (93, 9), (94, 9), (95, 9), (96, 9), (97, 9), (98, 9), (99, 9), (100, 9), (101, 9), (102, 9), (103, 9), (104, 9), (105, 9), (106, 9), (107, 9), (108, 9), (109, 9), (110, 9), (111, 9), (112, 9), (113, 9), (114, 9), (115, 9), (116, 9), (117, 9), (118, 9), (119, 9), (120, 9), (121, 9), (122, 9), (123, 9), (124, 9), (125, 9), (126, 9), (127, 9), (128, 9), (129, 9), (130, 8), (131, 8), (132, 8), (133, 8), (134, 8), (135, 8), (136, 8), (137, 8), (138, 8), (139, 8)}

theorem recipe_index_mem (i : Fin 104) :
    let r := manuscriptTable[i.val]!
    (r.cell.L,r.degree) ∈ recipeKeys := by
  have h : ∀ i : Fin 104,
      let r := manuscriptTable[i.val]!
      (r.cell.L,r.degree) ∈ recipeKeys := by decide +kernel
  exact h i


theorem recipe_key_bounds (p : ℕ×ℕ) (h : p∈recipeKeys) :
    4≤p.1 ∧ p.2≤10 := by
  have hp : ∀ p : ↥recipeKeys, 4≤p.val.1 ∧ p.val.2≤10 := by decide +kernel
  exact hp ⟨p,h⟩

end GBLinnikAngularExactRetained
