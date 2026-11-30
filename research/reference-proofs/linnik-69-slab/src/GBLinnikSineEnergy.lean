import GBLinnikBudget
import Mathlib.Algebra.Ring.GeomSum

open Finset
namespace GBLinnikSineEnergy

theorem cos_sum_eq_zero {N m : ℕ} (hm : 0 < m) (hmN : m < N) :
    (∑ n ∈ range N, Real.cos (2*Real.pi*(m:ℝ)*(n:ℝ)/N)) = 0 := by
  have hnp : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  let z : ℂ := Complex.exp (((2*Real.pi*(m:ℝ)/N : ℝ):ℂ)*Complex.I)
  have hz1 : z ≠ 1 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hz
    have hp : (2 : ℂ)*↑Real.pi*Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hM : (((m:ℝ)/N : ℝ):ℂ)*(2*↑Real.pi*Complex.I) = (k:ℂ)*(2*↑Real.pi*Complex.I) := by
      convert hk using 1 <;> push_cast <;> ring
    have hq := mul_right_cancel₀ hp hM
    have hkR : (m:ℝ)/N = (k:ℝ) := by exact_mod_cast hq
    have hpR : 0 < (m:ℝ)/N := div_pos (by exact_mod_cast hm) hnp
    have hlt : (m:ℝ)/N < 1 := (div_lt_one hnp).mpr (by exact_mod_cast hmN)
    rw [hkR] at hpR hlt
    have hp' : (0:ℤ) < k := by exact_mod_cast hpR
    have hl' : k < (1:ℤ) := by exact_mod_cast hlt
    omega
  have hzN : z^N = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have hArg : (N:ℂ)*(((2*Real.pi*(m:ℝ)/N:ℝ):ℂ)*Complex.I) =
        ((m:ℕ):ℂ)*(2*Real.pi*Complex.I) := by
      push_cast
      field_simp
    rw [hArg]
    exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (m:ℤ)
  have hsum := geom_sum_mul z N
  rw [hzN,sub_self,mul_eq_zero] at hsum
  have h := hsum.resolve_right (sub_ne_zero.mpr hz1)
  have hre := congrArg Complex.reCLM h
  rw [map_sum,map_zero] at hre
  convert hre using 1
  apply sum_congr rfl
  intro n hn
  change _ = (z^n).re
  dsimp only [z]
  rw [← Complex.exp_nat_mul]
  have hArg : (n:ℂ)*(((2*Real.pi*(m:ℝ)/N:ℝ):ℂ)*Complex.I) =
      (((2*Real.pi*(m:ℝ)*(n:ℝ)/N : ℝ):ℂ)*Complex.I) := by
    push_cast
    ring
  rw [hArg, Complex.exp_ofReal_mul_I_re]

theorem sin_fourth_fourier (x : ℝ) :
    Real.sin x ^ 4 = (3:ℝ)/8 - Real.cos (2*x)/2 + Real.cos (4*x)/8 := by
  rw [show 4*x = 2*(2*x) by ring]
  simp only [Real.cos_two_mul]
  linear_combination (Real.sin x^2-Real.cos x^2+1)*(Real.sin_sq_add_cos_sq x)

theorem normalization {N : ℕ} (hN : 2 < N) :
    (∑ n ∈ range N, Real.sin (Real.pi*(n:ℝ)/N)^4) = (3:ℝ)*N/8 := by
  simp_rw [sin_fourth_fourier,sum_add_distrib,sum_sub_distrib,← sum_div]
  have h1 := cos_sum_eq_zero (by decide : (0:ℕ)<1) (show 1<N by omega)
  have h2 := cos_sum_eq_zero (by decide : (0:ℕ)<2) hN
  have he1 (n : ℕ) : 2*(Real.pi*(n:ℝ)/N) = 2*Real.pi*(1:ℝ)*(n:ℝ)/N := by ring
  have he2 (n : ℕ) : 4*(Real.pi*(n:ℝ)/N) = 2*Real.pi*(2:ℝ)*(n:ℝ)/N := by ring
  simp_rw [he1,he2]
  simp only [Nat.cast_one] at h1
  simp only [Nat.cast_ofNat] at h2
  rw [h1,h2]
  simp
  ring

theorem normalization_on_exact_support {N : ℕ} (hN : 2 < N) :
    (∑ n ∈ Ico 1 (N+1), (Real.sin (Real.pi*(n:ℝ)/N)^2)^2) = (3:ℝ)*N/8 := by
  have hI : Ico (1:ℕ) (N+1) = insert N (Ico 1 N) := by
    ext n
    simp only [mem_Ico,mem_insert]
    omega
  have hR : range N = insert 0 (Ico 1 N) := by
    ext n
    simp only [mem_range,mem_Ico,mem_insert]
    omega
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hnpi : Real.pi*(N:ℝ)/N = Real.pi := by field_simp
  simp_rw [← pow_mul,show 2*2 = (4:ℕ) by decide]
  rw [hI,sum_insert (by simp),hnpi,Real.sin_pi]
  have h := normalization hN
  rw [hR,sum_insert (by simp)] at h
  simpa using h

end GBLinnikSineEnergy
#print axioms GBLinnikSineEnergy.normalization
#print axioms GBLinnikSineEnergy.normalization_on_exact_support
