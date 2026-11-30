import GBLinnikMajorAnalyticCompactInduced

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical
noncomputable section
namespace GBLinnikSelbergWeightedInduction
open GBLinnikMajorAnalyticCompactInduced

def twisted {q : ℕ} (χ : DirichletCharacter ℂ q) (R : Finset ℕ) (w : ℕ→ℝ) : ℂ :=
  ∑ n ∈ R, χ (n:ZMod q)*(Λ n:ℂ)*(w n:ℂ)

theorem induction_error {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hN : 0<N) (R : Finset ℕ) (hR : R⊆range (N+1)) (w : ℕ→ℝ) (hw : ∀ n∈R, |w n|≤1) :
    ‖twisted χ R w - twisted χ.primitiveCharacter R w‖ ≤
      (q.primeFactors.card:ℝ)*Real.log (N:ℝ) := by
  have : NeZero χ.conductor := ⟨fun h => NeZero.ne q ((Nat.zero_dvd.mp (h ▸ χ.conductor_dvd_level)))⟩
  unfold twisted
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have he (n : ℕ) (hn : n∈R) :
      ‖χ (n:ZMod q)*(Λ n:ℂ)*(w n:ℂ) - χ.primitiveCharacter (n:ZMod χ.conductor)*(Λ n:ℂ)*(w n:ℂ)‖ ≤
        if n.Coprime q then 0 else Λ n := by
    by_cases hc : n.Coprime q
    · have h := χ.primitiveCharacter_apply_of_isCoprime (show IsCoprime (n:ℤ) (q:ℤ) from hc.cast)
      push_cast at h
      rw [if_pos hc,h,sub_self,norm_zero]
    · have hu := mt (ZMod.isUnit_iff_coprime n q).mp hc
      rw [if_neg hc,MulChar.map_nonunit χ hu,zero_mul,zero_mul,zero_sub,norm_neg,norm_mul,norm_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right (by positivity) (hw n hn)).trans
        (mul_le_of_le_one_left vonMangoldt_nonneg (chi_bound _ _))
  refine (sum_le_sum he).trans ?_
  calc
    _ ≤ ∑ n ∈ range (N+1), if n.Coprime q then 0 else Λ n := by
      apply sum_le_sum_of_subset_of_nonneg hR
      intro n _ _
      split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
    _ = ∑ n ∈ (range (N+1)).filter (fun n => ¬n.Coprime q), Λ n := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : n.Coprime q <;> simp [h]
    _ ≤ _ := sum_vonMangoldt_not_coprime_le q N (NeZero.pos q) hN

theorem primitive_principal_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  have : NeZero χ.conductor := ⟨fun h => NeZero.ne q ((Nat.zero_dvd.mp (h ▸ χ.conductor_dvd_level)))⟩
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one,DirichletCharacter.eq_one_iff_conductor_eq_one,
    (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive]

end GBLinnikSelbergWeightedInduction
#print axioms GBLinnikSelbergWeightedInduction.induction_error
#print axioms GBLinnikSelbergWeightedInduction.primitive_principal_iff
