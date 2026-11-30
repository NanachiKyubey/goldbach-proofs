import GBLinnikNormalize
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace GBLinnikPrimePower
open GBLinnikSlabs GBLinnikNormalize

theorem oneThird_le_sqrt_scaled {x : ℝ} (hx : (10 : ℝ)^18 ≤ x) :
    x^(1/3 : ℝ) ≤ Real.sqrt x/1000 := by
  have hx0 : 0 ≤ x := by positivity
  have h1 : (1000 : ℝ)^6 ≤ x := by norm_num at hx ⊢; exact hx
  have hm := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (1000 : ℝ)^6) h1
    (by norm_num : (0 : ℝ) ≤ 1/6)
  have he : (((1000 : ℝ)^6)^(1/6 : ℝ)) = 1000 := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1000)]
    norm_num
  rw [he] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hx0 (1/3))
  rw [← Real.rpow_add (by linarith)] at hmul
  rw [show ((1/3:ℝ)+1/6) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hmul
  apply (le_div_iff₀ (by norm_num : (0 : ℝ)<1000)).mpr
  simpa [mul_comm] using hmul

theorem powerMass_le {N : ℕ} (hN : baseN < N) (hs : slab N ≤ 139) :
    Chebyshev.psi N - Chebyshev.theta N ≤ 2 * Real.sqrt N := by
  have hN0 : (10:ℕ)^18 ≤ N := (by decide : (10:ℕ)^18 ≤ baseN).trans hN.le
  have hn : (10:ℝ)^18 ≤ (N : ℝ) := by exact_mod_cast hN0
  have htwo : (2 : ℝ) ≤ N := by linarith
  have hLog₀ := log_le_effective hN rfl
  have hs' : (((slab N-2 : ℕ) : ℝ)) ≤ 137 := by exact_mod_cast (show slab N-2 ≤ 137 by omega)
  have hLog : Real.log N ≤ 137 := le_trans hLog₀ hs'
  have hLogPos : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hpow := oneThird_le_sqrt_scaled hn
  have hx0 : (0:ℝ) ≤ N := by positivity
  have hLog4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h1 := mul_le_mul_of_nonneg_right hLog4 (Real.sqrt_nonneg (N : ℝ))
  have h2 := mul_le_mul hpow hLog hLogPos (by positivity : 0 ≤ Real.sqrt (N : ℝ)/1000)
  have hOrig := (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound htwo).2
  linarith only [hOrig,h1,h2,Real.sqrt_nonneg (N : ℝ)]

open Finset

theorem conv_diff_bound {N M : ℕ} (hMN : M ≤ N)
    (p q w : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hpq : ∀ n, p n ≤ q n)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) (hqK : ∀ n ≤ N, q n ≤ K) :
    let Cp := ∑ n ∈ Ico 1 M, p n * p (M-n) * w n * w (M-n)
    let Cq := ∑ n ∈ Ico 1 M, q n * q (M-n) * w n * w (M-n)
    0 ≤ Cq-Cp ∧ Cq-Cp ≤ 2*K*(∑ n ∈ range (N+1), (q n-p n)) := by
  dsimp only
  rw [← sum_sub_distrib]
  let Δ : ℕ → ℝ := fun n => q n - p n
  have hΔ : ∀ n, 0 ≤ Δ n := fun n => sub_nonneg.mpr (hpq n)
  have he (n : ℕ) :
      q n * q (M-n) * w n * w (M-n) - p n * p (M-n) * w n * w (M-n) =
      (Δ n*q (M-n) + p n*Δ (M-n)) * (w n*w (M-n)) := by dsimp [Δ]; ring
  have hb (n : ℕ) (hn : n ≤ M) :
      (Δ n*q (M-n) + p n*Δ (M-n)) * (w n*w (M-n)) ≤ (Δ n+Δ (M-n))*K := by
    have hA : 0 ≤ Δ n*q (M-n)+p n*Δ (M-n) :=
      add_nonneg (mul_nonneg (hΔ n) ((hp0 _).trans (hpq _))) (mul_nonneg (hp0 _) (hΔ _))
    have hw : w n*w (M-n) ≤ 1 := by simpa using mul_le_mul (hw1 n) (hw1 (M-n)) (hw0 _) (by norm_num)
    calc
      _ ≤ (Δ n*q (M-n) + p n*Δ (M-n))*1 := mul_le_mul_of_nonneg_left hw hA
      _ = Δ n*q (M-n) + p n*Δ (M-n) := by ring
      _ ≤ Δ n*K + K*Δ (M-n) :=
        add_le_add (mul_le_mul_of_nonneg_left (hqK _ ((Nat.sub_le _ _).trans hMN)) (hΔ _))
          (mul_le_mul_of_nonneg_right ((hpq _).trans (hqK _ (hn.trans hMN))) (hΔ _))
      _ = _ := by ring
  constructor
  · apply sum_nonneg
    intro n hn
    rw [he]
    exact mul_nonneg
      (add_nonneg (mul_nonneg (hΔ n) ((hp0 _).trans (hpq _))) (mul_nonneg (hp0 _) (hΔ _)))
      (mul_nonneg (hw0 _) (hw0 _))
  · have hr : (∑ n ∈ range (M+1), Δ (M-n)) = ∑ n ∈ range (M+1), Δ n := by
      rw [← Finset.sum_range_reflect Δ (M+1)]
      simp
    calc
      _ ≤ ∑ n ∈ Ico 1 M, (Δ n + Δ (M-n))*K := by
        apply sum_le_sum
        intro n hn
        rw [he]
        exact hb n (mem_Ico.mp hn).2.le
      _ ≤ ∑ n ∈ range (M+1), (Δ n + Δ (M-n))*K :=
        sum_le_sum_of_subset_of_nonneg
          (fun n hn => mem_range.mpr (by have := (mem_Ico.mp hn).2; omega))
          (fun n _ _ => mul_nonneg (add_nonneg (hΔ _) (hΔ _)) hK)
      _ = 2*K * (∑ n ∈ range (M+1), Δ n) := by
        rw [← sum_mul, sum_add_distrib, hr]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun n _ _ => hΔ n)

noncomputable def primeLog (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

theorem primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  by_cases hn : Nat.Prime n
  · have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_le
    simp [primeLog,hn,Real.log_nonneg hh]
  · simp [primeLog,hn]

theorem primeLog_le (n : ℕ) : primeLog n ≤ ArithmeticFunction.vonMangoldt n := by
  by_cases hn : Nat.Prime n
  · simp [primeLog,hn,ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp [primeLog,hn,ArithmeticFunction.vonMangoldt_nonneg]

theorem discrepancyMass (N : ℕ) :
    ∑ n ∈ range (N+1), (ArithmeticFunction.vonMangoldt n-primeLog n) =
      Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  have hi : range (N+1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  rw [hi, sum_insert (by simp)]
  simp [primeLog]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : Nat.Prime p
  · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [h]

theorem sinWeightedConvDiff {N M : ℕ} (hN : baseN < N) (hs : slab N ≤ 139) (hMN : M ≤ N) :
    let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ))^2
    let conv : (ℕ → ℝ) → ℝ := fun a =>
      ∑ n ∈ Ico 1 M, a n * a (M-n) * w n * w (M-n)
    0 ≤ conv ArithmeticFunction.vonMangoldt - conv primeLog ∧
      conv ArithmeticFunction.vonMangoldt - conv primeLog ≤ 4 * Real.log N * Real.sqrt N := by
  dsimp only
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hh := conv_diff_bound hMN primeLog ArithmeticFunction.vonMangoldt
    (fun n => Real.sin (Real.pi*(n:ℝ)/N)^2) primeLog_nonneg primeLog_le
    (fun _ => sq_nonneg _) (fun _ => Real.sin_sq_le_one _) hlog (fun n hn => by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      by_cases hh : n=0
      · subst n; simpa using hlog
      · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hh)) (by exact_mod_cast hn))
  dsimp only at hh
  rw [discrepancyMass] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (powerMass_le hN hs) (by positivity : 0 ≤ 2*Real.log N)).trans_eq (by ring)

end GBLinnikPrimePower
#print axioms GBLinnikPrimePower.powerMass_le
#print axioms GBLinnikPrimePower.conv_diff_bound
#print axioms GBLinnikPrimePower.sinWeightedConvDiff
