import GBLinnikMajorAnalyticActualRow
import GBLinnikMajorAnalyticHadamardOrder
import GBLinnikMajorAnalyticCanonicalProduct
import Hadamard.General.Factorization
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

open Complex Filter Finset
namespace GBLinnikMajorAnalyticHadamardBridge
open GBLinnikMajorAnalyticCompletedZeros
  GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticHadamardInputs GBLinnikMajorAnalyticGlobalRow
  GBLinnikMajorAnalyticActualRow
open GBLinnikMajorAnalyticCanonicalProduct GBLinnikMajorAnalyticHadamardOrder
open Hadamard
open Hadamard.OrderOne

noncomputable def completedZeroFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) :
    ZeroSetMultiplicity (completion χ) where
  Zero := zeros χ
  z := Subtype.val
  isZero z := z.property
  mult := mult χ
  mult_pos := mult_pos χ hχ hp hGRH

theorem actual_canonical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) :
    canonicalLogDeriv (completion χ) (fun s : zeros χ => s.val) (mult χ) := by
  let Z := completedZeroFamily χ hχ hp hGRH
  let _ : Countable Z.Zero := zeros_countable χ hχ hp hGRH
  have hf := completion_differentiable χ hχ
  have hfin := completion_hasFiniteOrder χ hχ hp
  have ho := completion_order_le_one χ hχ hp
  have hZ (s : ℂ) : completion χ s = 0 ↔ ∃ z : Z.Zero, s = Z.z z := by
    constructor
    · intro h
      exact ⟨⟨s,h⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact Z.isZero z
  have hinj : Function.Injective Z.z := fun x y h => Subtype.ext h
  have hNZ (z : Z.Zero) : Z.z z ≠ 0 := by
    intro he
    have hz := Z.isZero z
    rw [he] at hz
    exact completion_nonzero χ hGRH hχ hp hz
  have hmult (z : Z.Zero) : analyticOrderNatAt (completion χ) (Z.z z) = Z.mult z := rfl
  have hS := Hadamard.General.summable_mult_div_norm_pow_of_order_le
    hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hS' : Summable (fun z : zeros χ => (mult χ z:ℝ)/‖z.val‖^2) := by
    norm_num at hS
    exact hS
  obtain ⟨g,hg,hEq⟩ := Hadamard.General.hadamard_factorization_general
    _ hf hfin (by norm_num : (0:ℝ) ≤ 1) ho Z hZ hinj hNZ hmult
  have hg₁ : g.natDegree ≤ 1 := by norm_num at hg; exact hg
  obtain ⟨A,B,hgAB⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg₁
  refine canonical_from_product _ (fun s : zeros χ => s.val) (mult χ)
    (fun s hs z he => hs (he.symm ▸ z.property)) hNZ hS' A B ?_
  intro s
  have he := hEq s
  norm_num only [Nat.floor_one] at he
  change completion χ s = Complex.exp (g.eval s) *
    (∏' j : (Σ i : zeros χ, Fin (mult χ i)), weierstrass_E 1 (s/j.1.val)) at he
  rw [hgAB] at he
  simpa using he

theorem actual_dirichlet_poisson_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing) {σ : ℝ} (hσ : 1/2 < σ) (t : ℝ) :
    HasSum (fun s : zeros χ => (analyticOrderNatAt χ.LFunction s.val : ℝ) *
       ((σ-1/2)/(Real.pi*((σ-1/2)^2+(t-s.val.im)^2))))
      ((logDeriv (completion χ) (point σ t)).re/Real.pi) :=
  dirichlet_poisson_row χ hχ hp hGRH (actual_canonical χ hχ hp hGRH) hσ t

theorem actual_finite_hadamard_row {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hp : χ.IsPrimitive) (hGRH : rightNonvanishing)
    (t : ℝ) (Z : Finset (zeros χ)) :
    (∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s.val : ℝ) *
      (4/(4+(t-s.val.im)^2))) ≤ (2:ℝ)*(logDeriv (completion χ) (point (5/2) t)).re :=
  finite_hadamard_row χ hχ hp hGRH (actual_canonical χ hχ hp hGRH) t Z

end GBLinnikMajorAnalyticHadamardBridge
#print axioms GBLinnikMajorAnalyticHadamardBridge.actual_dirichlet_poisson_row

#print axioms GBLinnikMajorAnalyticHadamardBridge.actual_finite_hadamard_row
