import GBLinnikMajorAnalyticCompactParseval
import GBLinnikMinorConjugateFiber

open Finset
open scoped BigOperators
noncomputable section
namespace GBLinnikMinorGaussNorm
open GBLinnikMajorAnalyticCompactGauss (gauss)
open GBLinnikMajorAnalyticCompactParseval (matrix_parseval unit_char_orthog)
variable {q : ℕ} [NeZero q]

theorem gaussSum_inv_eq_unit (ψ : AddChar (ZMod q) ℂ) (χ : DirichletCharacter ℂ q) :
    gaussSum χ⁻¹ ψ = gauss (fun x => ψ x) χ := by
  classical
  let e : (ZMod q)ˣ ↪ ZMod q := ⟨Units.val, Units.val_injective⟩
  unfold gaussSum gauss
  have h (u : (ZMod q)ˣ) :
      χ⁻¹ (e u) * ψ (e u) = ψ ↑u * χ ((u:ZMod q)⁻¹) := by
    change χ⁻¹ (u:ZMod q) * ψ ↑u = _
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, mul_comm]
  rw [show (∑ u : (ZMod q)ˣ, ψ ↑u * χ ((u:ZMod q)⁻¹)) =
       ∑ u ∈ univ.map e, χ⁻¹ u * ψ u by rw [sum_map]; exact sum_congr rfl fun u _ => (h u).symm]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  have hx' : ¬ IsUnit x := by
    rintro ⟨u,rfl⟩
    exact hx (mem_map.mpr ⟨u,mem_univ _,rfl⟩)
  rw [MulChar.map_nonunit _ hx',zero_mul]

theorem sum_sq (ψ : AddChar (ZMod q) ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ψ‖^2) = (q.totient:ℝ)^2 := by
  rw [← Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q))
    (fun χ => ‖gaussSum χ ψ‖^2)]
  change (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ⁻¹ ψ‖^2) = _
  simp_rw [gaussSum_inv_eq_unit]
  have h := matrix_parseval
    (fun (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) => χ ((u:ZMod q)⁻¹))
    (fun (u : (ZMod q)ˣ) => ψ (u:ZMod q)) (q.totient:ℝ)
    (fun u v => by simpa only [Complex.ofReal_natCast] using unit_char_orthog q u v)
  unfold gauss
  simp_rw [mul_comm (ψ _)]
  rw [h]
  simp only [AddChar.norm_apply, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient]
  ring

theorem sum_norm_sharp (ψ : AddChar (ZMod q) ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ψ‖) ≤
      (q.totient:ℝ)*√(q.totient:ℝ) := by
  have hCard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun χ : DirichletCharacter ℂ q => ‖gaussSum χ ψ‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,hCard,sum_sq] at h
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simpa only [mul_one] using h

theorem sum_norm (ψ : AddChar (ZMod q) ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖gaussSum χ ψ‖) ≤ (q.totient:ℝ)*√(q:ℝ) :=
  (sum_norm_sharp ψ).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)) (by positivity))

#print axioms sum_norm_sharp
#print axioms sum_norm
end GBLinnikMinorGaussNorm
