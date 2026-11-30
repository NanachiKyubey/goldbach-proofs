import GBLinnikDir6ScalarNat
import GBLinnikDir6HighLink

open Finset
namespace GBLinnikDir6.ScalarNat
open GBLinnikWeilExpCertificate

private theorem fact_eq (n : ℕ) : fact n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fact,Nat.factorial_succ,ih]

private theorem den_pos {y : ℕ} (hy : 0<y) : (0:ℚ)<(den y:ℚ) := by
  unfold den
  rw [fact_eq]
  positivity

private theorem term_exact {x y k : ℕ} (hy : 0<y) (hk : k<24) :
    (term x y k:ℚ)=((x:ℚ)/y)^k/(k.factorial:ℚ)*(den y:ℚ) := by
  have hdvd : k.factorial∣(23:ℕ).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  have hc : (k.factorial:ℚ)*(((23:ℕ).factorial) / k.factorial:ℕ)=(23:ℕ).factorial := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hcn : (k.factorial:ℚ)≠0 := by positivity
  have hy0 : (y:ℚ)≠0 := by positivity
  have hp : ((y:ℚ)^(23-k))*((y:ℚ)^k)=(y:ℚ)^23 := by rw [←pow_add,show 23-k+k=23 by omega]
  unfold term den
  simp only [fact_eq,Nat.cast_mul,Nat.cast_pow]
  rw [div_pow,div_div,div_mul_eq_mul_div]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hy0) hcn)).2
  calc
    (x:ℚ)^k*(y:ℚ)^(23-k)*(↑(((23:ℕ).factorial) / k.factorial):ℚ)*((y:ℚ)^k*(k.factorial:ℚ)) =
        (x:ℚ)^k*((y:ℚ)^(23-k)*(y:ℚ)^k)*((k.factorial:ℚ)*(↑(((23:ℕ).factorial) / k.factorial):ℚ)) := by ring
    _ = _ := by rw [hp,hc]; ring

private theorem pol_exact {x y : ℕ} (hy : 0<y) :
    (pol x y:ℚ)=qSum ((x:ℚ)/y) 24*(den y:ℚ) := by
  have e (f : ℕ→ℕ) : ((List.range 24).map f).sum=∑ j∈range 24,f j := by
    induction (24:ℕ) with
    | zero => simp
    | succ n ih => simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,sum_range_succ,ih]
  rw [pol,e,Nat.cast_sum,qSum,sum_mul]
  exact sum_congr rfl (fun k hk => term_exact hy (mem_range.mp hk))

theorem sound {U A x y e f : ℕ} (h : check U A x y e f=true) :
    GBLinnikDir6.cmp U A ((128:ℚ)*x/y) ((e:ℚ)/f) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hy,hf⟩,hP⟩,hV⟩ := h
  have hY : (0:ℚ)<y := by exact_mod_cast hy
  have hF : (0:ℚ)<f := by exact_mod_cast hf
  refine ⟨by positivity,?_,?_⟩
  · rw [show (((128:ℚ)*x/y)/128)=(x:ℚ)/y by ring]
    have hQ : (A:ℚ)*(den y:ℚ) ≤ (10:ℚ)^11*(pol x y:ℚ) := by exact_mod_cast hP
    rw [pol_exact hy,←mul_assoc] at hQ
    have hR : (A:ℚ) ≤ (10:ℚ)^11*qSum ((x:ℚ)/y) 24 :=
      (le_of_mul_le_mul_right hQ (den_pos hy))
    exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hR)
  · have hQ : (U:ℚ)*1411*((10:ℚ)^11)^128*(f:ℚ) ≤ 3*(e:ℚ)*(A:ℚ)^128 := by exact_mod_cast hV
    have hEq : 3*((e:ℚ)/f)*(A:ℚ)^128 = (3*(e:ℚ)*(A:ℚ)^128)/f := by ring
    rw [hEq]
    exact (le_div_iff₀ hF).mpr hQ

end GBLinnikDir6.ScalarNat
#print axioms GBLinnikDir6.ScalarNat.sound
