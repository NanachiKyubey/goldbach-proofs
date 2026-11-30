import GBLinnikMajorAnalyticGlobalRow
import Hadamard.OrderOne.LogDerivMultiplicity

open Complex Filter Finset
namespace GBLinnikMajorAnalyticCanonicalProduct
open GBLinnikMajorAnalyticGlobalRow
open Hadamard
open Hadamard.OrderOne

/-- A direct adapter from the library's repeated-zero product to the indexed
multiplicity-weighted logarithmic derivative. -/
theorem canonical_from_product {ι : Type} (f : ℂ → ℂ) (ρ : ι → ℂ) (m : ι → ℕ)
    (hne : ∀ z, f z ≠ 0 → ∀ i, z ≠ ρ i) (hρ : ∀ i, ρ i ≠ 0)
    (hM : Summable (fun i => (m i:ℝ)/‖ρ i‖^2))
    (A B : ℂ) (hF : ∀ z, f z = Complex.exp (A*z+B) *
      ∏' j : (Σ i : ι, Fin (m i)), weierstrass_E 1 (z/ρ j.1)) :
    canonicalLogDeriv f ρ m := by
  let J := (Σ i : ι, Fin (m i))
  have hM' : Summable (fun j : J => (1:ℝ)/‖ρ j.1‖^2) := by
    apply (summable_sigma_of_nonneg (fun _ : J => by positivity)).2
    constructor
    · intro i; exact (hasSum_fintype _).summable
    · simpa [J,tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one_div,div_eq_mul_inv] using hM
  refine ⟨A,?_⟩
  intro z hz
  let g (i : ι) := z/(ρ i * (z-ρ i))
  have hE (i : ι) : g i = term (ρ i) z := by
    unfold g term
    field_simp [hρ i, sub_ne_zero.mpr (hne z hz i)]
    ring
  have hS : Summable (fun j : J => g j.1) := by
    have h := summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
      (z := fun j : J => ρ j.1) (fun j => hρ j.1) hM' z (fun j => hne z hz j.1)
    have hEq (j : J) : logDeriv (fun w : ℂ => weierstrass_E 1 (w/ρ j.1)) z = g j.1 :=
      logDeriv_weierstrass_E_one_div (hρ j.1) (hne z hz j.1)
    simpa only [hEq] using h
  have hSM : Summable (fun i : ι => (m i:ℂ) * g i) := by
    have h := hS.sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => g i)).summable)
    simpa only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
  constructor
  · simpa only [hE] using hSM
  · have hlog := logDeriv_exp_mul_tprod_weierstrass_E_one_eq_tsum_of_summable_inv_norm_sq
      (z := fun j : J => ρ j.1) (fun j => hρ j.1) hM' z (fun j => hne z hz j.1) A B
    rw [funext hF]
    rw [hlog, hS.tsum_sigma' (fun i => (hasSum_fintype (fun _ : Fin (m i) => g i)).summable)]
    simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, hE]

end GBLinnikMajorAnalyticCanonicalProduct
#print axioms GBLinnikMajorAnalyticCanonicalProduct.canonical_from_product
