import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset MeasureTheory
open scoped ComplexConjugate Interval

namespace Conjectures.Cuts.Task4c70ee20e7a3df3e90782f72
-- Parseval for finite exponential sums on [0, 1]: adapted from the verified module
-- Conjectures.Cuts.Taske279f058a85d26bca8e383a7 (Yuanhang Chang, PR 4707).
noncomputable def phase (x:ℝ):ℂ:=Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
theorem phase_add (x y:ℝ):phase (x+y)=phase x*phase y:=by
 unfold phase
 rw [← Complex.exp_add]
 congr 1
 push_cast
 ring
noncomputable def poly (N:ℕ) (b:ℕ→ℂ) (t:ℝ):ℂ:=
 ∑j∈range N,b j*phase ((j:ℝ)*t)
private theorem aW3 (m:ℤ):
  (∫ t in (0:ℝ)..1,phase ((m:ℝ)*t))=if m=0 then 1 else 0:=by
 by_cases hm:m=0
 ·subst m
  simp [phase]
 let c:ℂ:=(m:ℂ)*(2*Real.pi*Complex.I)
 have he (t:ℝ):phase ((m:ℝ)*t)=Complex.exp (c*(t:ℂ)):=by
  unfold phase c
  congr 1
  push_cast
  ring
 have hc:c≠0:=by
  dsimp [c]
  exact mul_ne_zero (by exact_mod_cast hm)
   (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero)
 simp_rw [he]
 rw [integral_exp_mul_complex hc]
 simp [hm,c,Complex.exp_int_mul_two_pi_mul_I]
private theorem LV (t:ℝ):conj (phase t)=phase (-t):=by
 unfold phase
 rw [← Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
 push_cast
 ring
theorem parseval (N:ℕ) (b:ℕ→ℂ):
  (∫ t in (0:ℝ)..1, ‖poly N b t‖^2)=∑k∈range N, ‖b k‖^2:=by
 let term (k j:ℕ) (t:ℝ):=
  (conj (b k)*b j)*phase ((((j:ℤ)-(k:ℤ)):ℝ)*t)
 let cross (t:ℝ):=∑k∈range N,∑j∈range N,term k j t
 have hc (k j:ℕ):Continuous (term k j):=by
  unfold term phase
  fun_prop
 have hcross:Continuous cross:=continuous_finsetSum _ fun k _=>
  continuous_finsetSum _ fun j _=>hc k j
 have hexpand (t:ℝ):((‖poly N b t‖^2:ℝ):ℂ)=cross t:=by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [poly,cross,map_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>?_
  dsimp [term]
  simp only [map_mul,LV]
  simp only [Int.cast_natCast]
  rw [show ((j:ℝ)-(k:ℝ))*t=
   -((k:ℝ)*t)+(j:ℝ)*t by ring,phase_add]
  ring
 have hint:(∫ t in (0:ℝ)..1,cross t)=(↑(∑k∈range N, ‖b k‖^2):ℂ):=by
  dsimp only [cross]
  rw [intervalIntegral.integral_finsetSum
   (fun k _=>(continuous_finsetSum _ fun j _=>hc k j).intervalIntegrable _ _),
   Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum fun j _=>(hc k j).intervalIntegrable _ _]
  have hmode (j:ℕ):(∫ t in (0:ℝ)..1,term k j t)=
    (conj (b k)*b j)*(if j=k then 1 else 0):=by
   have hm:(∫ t in (0:ℝ)..1,phase (((j:ℝ)-(k:ℝ))*t))=
     if j=k then 1 else 0:=by
    simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero,Int.ofNat_inj]
     using aW3 ((j:ℤ)-(k:ℤ))
   unfold term
   rw [intervalIntegral.integral_const_mul]
   exact congrArg ((conj (b k)*b j)*·) hm
  simp only [hmode]
  rw [Finset.sum_eq_single_of_mem k hk]
  ·simp [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  ·intro j _ hne
   simp [hne]
 have hre:
   (∫ t in (0:ℝ)..1,(cross t).re)=(∫ t in (0:ℝ)..1,cross t).re:=by
  rw [intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1),
   intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  exact integral_re (hcross.intervalIntegrable (0:ℝ) 1).1
 calc
  _=∫ t in (0:ℝ)..1,(cross t).re:=by
   apply intervalIntegral.integral_congr
   intro t _
   simpa only [Complex.ofReal_re] using congrArg Complex.re (hexpand t)
  _=_:=by rw [hre,hint,Complex.ofReal_re]
end Conjectures.Cuts.Task4c70ee20e7a3df3e90782f72

theorem Conjectures.Cuts.Task4c70ee20e7a3df3e90782f72 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), ↑(x3 x5) * x1 (↑x5 * x4); have x3 : ℕ → ℝ := fun (x3 : ℕ) => if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ArithmeticFunction.vonMangoldt x4 - x3 x4; ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x2 x6 x4 x8‖ ^ (2 : ℕ) ≤ ↑x6 / (96000 : ℝ)) := by
  dsimp only
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (by norm_num : (0 : ℝ) < 1 / 500)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.1 hlo
  refine ⟨max 3 ⌈X0⌉₊, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_left hn
  have hnX : X0 ≤ (n : ℝ) := le_trans (Nat.le_ceil X0) (by exact_mod_cast le_of_max_le_right hn)
  have hnpos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hpsi : ∑ k ∈ Finset.range (n + 1), (if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k)
      ≤ 2 * Real.sqrt n * Real.log n := by
    have hr : Finset.range (n + 1) = Finset.Icc 0 n := by
      ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt k)
    have hP : ∑ k ∈ (Finset.range (n + 1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt k
        = Chebyshev.theta n := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, ← hr]
      exact Finset.sum_congr rfl fun k hk =>
        ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hk).2
    have hT : ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, ← hr]
    have hNP : ∑ k ∈ Finset.range (n + 1), (if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k)
        = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp_all
    have habs := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hn1
    rw [hNP]
    have : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k
        = Chebyshev.psi n - Chebyshev.theta n := by linarith [hsplit, hP, hT]
    rw [this]
    exact le_trans (le_abs_self _) habs
  have hcoef : ∀ k ∈ Finset.range (n + 1),
      (ArithmeticFunction.vonMangoldt k - (if Nat.Prime k then Real.log k else 0)) ^ 2 ≤
      (if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k * Real.log n) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    by_cases hp : Nat.Prime k
    · simp [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · have h0 : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : ArithmeticFunction.vonMangoldt k ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log k ≤ Real.log n := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0; simp [hlogn]
        · exact Real.log_le_log (by exact_mod_cast hk0) hkn
      rw [if_neg hp, if_neg hp]
      nlinarith
  have hX := hX0 n hnX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogn,
    abs_of_nonneg (Real.rpow_nonneg hnpos.le _)] at hX
  have hlog2 : Real.log n ^ 2 ≤ (1 / 250000) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : Real.log n ^ 2 ≤ ((1 / 500) * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hlogn hX 2
    have e : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num
    calc Real.log n ^ 2 ≤ ((1 / 500) * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := h1
      _ = (1 / 250000) * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ = (1 / 250000) * (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [e]
  have hsq : Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 2) = n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnpos]
    norm_num
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have key : ∫ t in (0 : ℝ)..1, ‖Conjectures.Cuts.Task4c70ee20e7a3df3e90782f72.poly (n + 1)
      (fun k => ((ArithmeticFunction.vonMangoldt k - (if Nat.Prime k then Real.log k else 0) : ℝ) : ℂ)) t‖ ^ 2
      ≤ (n : ℝ) / 96000 := by
    rw [Conjectures.Cuts.Task4c70ee20e7a3df3e90782f72.parseval]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ∑ k ∈ Finset.range (n + 1),
          (ArithmeticFunction.vonMangoldt k - (if Nat.Prime k then Real.log k else 0)) ^ 2
        ≤ ∑ k ∈ Finset.range (n + 1), (if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k * Real.log n) :=
          Finset.sum_le_sum hcoef
      _ = Real.log n * ∑ k ∈ Finset.range (n + 1),
            (if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> ring
      _ ≤ Real.log n * (2 * Real.sqrt n * Real.log n) := by gcongr
      _ = 2 * Real.sqrt n * Real.log n ^ 2 := by ring
      _ ≤ 2 * Real.sqrt n * ((1 / 250000) * (n : ℝ) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = (n : ℝ) / 125000 := by rw [show 2 * Real.sqrt n * ((1 / 250000) * (n : ℝ) ^ ((1 : ℝ) / 2))
            = (2 / 250000) * (Real.sqrt n * (n : ℝ) ^ ((1 : ℝ) / 2)) by ring, hsq]; ring
      _ ≤ (n : ℝ) / 96000 := by
          have : (0 : ℝ) ≤ n := hnpos.le
          linarith
  exact key
