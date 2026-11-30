import GBLinnikMajorAnalyticCompactPhiCumulative
import Mathlib.Data.Nat.Prime.Basic

open Finset Nat ArithmeticFunction
open scoped zeta
namespace GBLinnikMajorAnalyticCompactPhiEuler
open GBLinnikMajorAnalyticCompactPhi
open GBLinnikMajorAnalyticCompactPhiCumulative
noncomputable section

def weightedPhi : ArithmeticFunction ℝ where
  toFun n := invPhi n/(n:ℝ)
  map_zero' := by simp [invPhi_apply]

lemma weightedPhi_apply (n : ℕ) : weightedPhi n=invPhi n/(n:ℝ) := rfl

lemma weighted_nonneg (n : ℕ) : 0≤weightedPhi n := by rw [weightedPhi_apply,invPhi_apply]; positivity

lemma weightedPhi_mult : IsMultiplicative weightedPhi := by
  constructor
  · norm_num [weightedPhi_apply,invPhi_apply]
  · intro a b h
    simp only [weightedPhi_apply,Nat.cast_mul,invPhi_mult.map_mul_of_coprime h]
    exact mul_div_mul_comm _ _ _ _

def oddPrimesLE (Q : ℕ) : Finset ℕ := (Nat.primesLE Q).filter (fun p => p≠2)

def eulerWeight (p : ℕ) : ℝ := 1+1/((p:ℝ)*((p:ℝ)-1))

lemma eulerWeight_ge_one {p : ℕ} (hp : p.Prime) : 1≤eulerWeight p := by
  unfold eulerWeight
  have hp' : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  exact le_add_of_nonneg_right (by positivity)

/-- Euler-product upper bound for the weighted finite divisor sum. -/
theorem finite_euler_bound (Q : ℕ) :
    (∑ n ∈ sqOdds Q, invPhi n/(n:ℝ)) ≤ ∏ p ∈ oddPrimesLE Q, eulerWeight p := by
  classical
  let T := oddPrimesLE Q
  let M := ∏ p ∈ T,p
  have hTp (p : ℕ) (hp : p∈T) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hM : M.primeFactors=T := Nat.primeFactors_prod hTp
  have hSq : Squarefree M := by simpa only [hM] using Nat.squarefree_prod_primeFactors M
  have hsub : sqOdds Q⊆M.divisors := by
    intro n hn
    obtain ⟨hn0,hnQ,hnOdd,hnSq⟩ := sqOdds_mem.mp hn
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hSq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hnSq]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hD := Nat.dvd_of_mem_primeFactors hp
    have hpQ := (Nat.le_of_dvd hn0 hD).trans hnQ
    have hp2 : p≠2 := by
      intro h
      subst p
      exact (Nat.not_even_iff_odd.mpr hnOdd) (even_iff_two_dvd.mpr hD)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpQ,hP⟩,hp2⟩
  have hc := ArithmeticFunction.IsMultiplicative.prodPrimeFactors_add_of_squarefree
    (f:=(↑ζ : ArithmeticFunction ℝ)) (g:=weightedPhi) isMultiplicative_zeta.natCast weightedPhi_mult hSq
  rw [ArithmeticFunction.prodPrimeFactors_apply hSq.ne_zero,hM,coe_zeta_mul_apply] at hc
  calc
    _ ≤ ∑ n ∈ M.divisors, weightedPhi n := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => weighted_nonneg n)
    _ = ∏ p ∈ T, ((↑ζ:ArithmeticFunction ℝ)+weightedPhi) p := hc.symm
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have hh := hTp p hp
      rw [ArithmeticFunction.add_apply,weightedPhi_apply,primeInvPhi hh,natCoe_apply,zeta_apply_ne hh.ne_zero,Nat.cast_one]
      unfold eulerWeight
      rw [one_div,mul_inv]
      ring

end
end GBLinnikMajorAnalyticCompactPhiEuler
#print axioms GBLinnikMajorAnalyticCompactPhiEuler.finite_euler_bound
