import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
# Explicit lower bound for `ψ(x; q, a) - x / φ(q)` under GRH

Adapted from the accepted cut `Conjectures.Cuts.Taskbd6e4b66b25b700fab02fa07`
(identical hypotheses, upper-bound conclusion): Parts 1-4 below are copied verbatim
(namespace renamed) and prove, under Mathlib GRH, for `x ≥ 10^8`, `3 ≤ q < √x` and any
primitive non-principal Dirichlet character `χ` mod `q`,
`‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ(n) χ(n)‖ ≤ √x * (log² x / (8π) + log q log x / (2π) + (3/4) log x + (1/2) log q)`.
The final section adds the lower-bound arithmetic-progression step.

# Explicit bound for `∑_{n ≤ x} Λ(n) χ(n)` under GRH

For `x ≥ 10^8`, `3 ≤ q < √x`, and any primitive non-principal Dirichlet character `χ` mod `q`,
assuming Mathlib GRH, we prove
`‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ(n) χ(n)‖ ≤ √x * (log² x / (8π) + log q log x / (2π) + (3/4) log x + (1/2) log q)`.
-/

namespace Conjectures.Cuts.Task702cd4b33528850db52a665a_aux

open Complex Real MeasureTheory Filter Set Conjectures.Goldbach.GmDirichletZeroCountAux
open scoped BigOperators ArithmeticFunction ComplexConjugate Interval Topology

/-! ## Part 1: Explicit bound on `Re (logDeriv (completedLFunction χ) 2)` -/

private lemma log_three_lt : Real.log 3 < 1.1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.1) 6
  have hpoly : (3 : ℝ) < ∑ i ∈ Finset.range 6, (1.1 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hpoly.trans_le h

private lemma log_five_lt : Real.log 5 < 1.61 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.61) 8
  have hpoly : (5 : ℝ) < ∑ i ∈ Finset.range 8, (1.61 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hpoly.trans_le h

private lemma log_seven_lt : Real.log 7 < 1.95 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.95) 7
  have hpoly : (7 : ℝ) < ∑ i ∈ Finset.range 7, (1.95 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hpoly.trans_le h

private lemma log_pi_gt : 1.14 < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h := Real.exp_bound (x := (0.14 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  have he := (abs_le.mp h).2
  have hpoly : ∑ i ∈ Finset.range 5, (0.14 : ℝ) ^ i / (i.factorial : ℝ) +
      |(0.14 : ℝ)| ^ 5 * ((6 : ℝ) / ((5 : ℕ).factorial * 5)) < 1.151 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hexp014 : Real.exp (0.14 : ℝ) < 1.151 := by
    have hsub : Real.exp 0.14 - ∑ m ∈ Finset.range 5, (0.14 : ℝ) ^ m / (m.factorial : ℝ) ≤
        |(0.14 : ℝ)| ^ 5 * ((6 : ℝ) / ((5 : ℕ).factorial * 5)) := by
      simpa using he
    linarith
  have hexp_eq : Real.exp (1.14 : ℝ) = Real.exp 1 * Real.exp 0.14 := by
    rw [← Real.exp_add]; norm_num
  rw [hexp_eq]
  have hmul : Real.exp 1 * Real.exp 0.14 < 2.7182818286 * 1.151 :=
    mul_lt_mul' Real.exp_one_lt_d9.le hexp014 (Real.exp_pos _).le (by norm_num)
  linarith [Real.pi_gt_d4]

private lemma log_div_sq_telescope {n : ℕ} (hn : 4 ≤ n) :
    Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤
      (Real.log ((n - 1 : ℕ) : ℝ) + 1) / ((n - 1 : ℕ) : ℝ) - (Real.log (n : ℝ) + 1) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hnm1_eq]
  have hn_pos : (0 : ℝ) < n := by linarith
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hlog_ratio : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    have h2 : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hlog_sub : Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) ≤ 1 / ((n : ℝ) - 1) := by
    rwa [Real.log_div hn_pos.ne' hm_pos.ne'] at hlog_ratio
  have hlog4 : (n : ℝ) / ((n : ℝ) - 1) ≤ Real.log (n : ℝ) := by
    have h2 : Real.log 4 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnr
    have h4 : (n : ℝ) / ((n : ℝ) - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hl4 : (4 / 3 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    linarith
  have hkey : ((n : ℝ) - 1) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) ≤ 1 := by
    calc ((n : ℝ) - 1) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1))
        ≤ ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1)) := by gcongr
      _ = 1 := by field_simp
  have hdiff : ((Real.log ((n : ℝ) - 1) + 1) / ((n : ℝ) - 1) - (Real.log (n : ℝ) + 1) / (n : ℝ)) =
      (Real.log ((n : ℝ) - 1) + 1 - ((n : ℝ) - 1) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1))) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
    field_simp; ring
  rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1 / ((n : ℝ) - 1) ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hm_pos hn_pos]
    have := (div_le_iff₀ hm_pos).mp hlog4
    linarith
  have h2 : Real.log (n : ℝ) - 1 / ((n : ℝ) - 1) ≤ Real.log ((n : ℝ) - 1) := by linarith
  have hnum : ((n : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) ≤
      Real.log ((n : ℝ) - 1) + 1 - ((n : ℝ) - 1) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1)) := by
    have hA : ((n : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) = Real.log (n : ℝ) - Real.log (n : ℝ) / (n : ℝ) := by
      field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_right hnum hn_pos.le
  have hleft : ((n : ℝ) - 1) * Real.log (n : ℝ) / (n : ℝ) * (n : ℝ) =
      Real.log (n : ℝ) * ((n : ℝ) - 1) := by field_simp
  rw [hleft] at hmul
  calc Real.log (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1))
      = Real.log (n : ℝ) * ((n : ℝ) - 1) * (n : ℝ) := by ring
    _ ≤ (Real.log ((n : ℝ) - 1) + 1 - ((n : ℝ) - 1) * (Real.log (n : ℝ) - Real.log ((n : ℝ) - 1))) * (n : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hn_pos.le
    _ = _ := by ring

private lemma not_isPrimePow_of_mul_coprime {n a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : Nat.Coprime a b) (hab : n = a * b) : ¬ IsPrimePow n := by
  rintro ⟨p, k, hp, -, hpk⟩
  have hpn : Nat.Prime p := Nat.prime_iff.mpr hp
  have dvd_side : ∀ {c : ℕ}, 1 < c → c ∣ p ^ k → p ∣ c := by
    intro c hc hcpk
    rcases Nat.exists_prime_and_dvd hc.ne' with ⟨q, hq, hqc⟩
    have hqp : q ∣ p := hq.dvd_of_dvd_pow (hqc.trans hcpk)
    rw [← (Nat.prime_dvd_prime_iff_eq hq hpn).mp hqp]
    exact hqc
  have hpa : p ∣ a := dvd_side ha ⟨b, by rw [← hab, hpk]⟩
  have hpb : p ∣ b := dvd_side hb ⟨a, by rw [mul_comm, ← hab, hpk]⟩
  have hdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa hpb
  exact hpn.not_dvd_one hdvd1

private lemma tsum_vonMangoldt_div_sq_le :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) ≤ 0.75 := by
  have hsum_lam : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) := by
    have hL := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
      (s := (2 : ℂ)) (by norm_num)).norm
    refine Summable.of_nonneg_of_le
      (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) (fun n => ?_) hL
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, MulChar.one_apply, one_mul,
        Complex.norm_real, Complex.norm_natCast, norm_pow]
      norm_num
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hsplit : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) =
      (∑ n ∈ Finset.range 17, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) +
        ∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + 17) : ℝ) / ((k + 17 : ℕ) : ℝ) ^ 2 := by
    simpa [add_comm] using (Summable.sum_add_tsum_nat_add 17 hsum_lam).symm
  have hhead : (∑ n ∈ Finset.range 17, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) ≤ 0.514 := by
    have h_zero : ∀ n ∈ Finset.range 17,
        (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 ≤
          if n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 then Real.log 2 / (n : ℝ) ^ 2
          else if n = 3 ∨ n = 9 then Real.log 3 / (n : ℝ) ^ 2
          else if n = 5 then Real.log 5 / 25
          else if n = 7 then Real.log 7 / 49
          else if n = 11 ∨ n = 13 then (4 * Real.log 2) / (n : ℝ) ^ 2
          else 0 := by
      intro n hn
      have hn17 : n < 17 := Finset.mem_range.mp hn
      interval_cases n
      · simp
      · simp [ArithmeticFunction.vonMangoldt_apply_one]
      · simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      · simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
      · have h4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
        simp [h4]
      · simp [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]; norm_num
      · have hnp : ¬ IsPrimePow 6 :=
          not_isPrimePow_of_mul_coprime (a := 2) (b := 3) (by norm_num) (by norm_num) (by decide) rfl
        simp [ArithmeticFunction.vonMangoldt_apply, hnp]
      · simp [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7)]; norm_num
      · have h8 : ArithmeticFunction.vonMangoldt 8 = Real.log 2 := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
        simp [h8]
      · have h9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three, Nat.cast_ofNat]
        simp [h9]
      · have hnp : ¬ IsPrimePow 10 :=
          not_isPrimePow_of_mul_coprime (a := 2) (b := 5) (by norm_num) (by norm_num) (by decide) rfl
        simp [ArithmeticFunction.vonMangoldt_apply, hnp]
      · simp only [show ¬(11 = 2 ∨ 11 = 4 ∨ 11 = 8 ∨ 11 = 16) by decide,
          show ¬(11 = 3 ∨ 11 = 9) by decide, show (11 : ℕ) ≠ 5 by decide,
          show (11 : ℕ) ≠ 7 by decide, show (11 = 11 ∨ 11 = 13) by decide, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by norm_num : (0 : ℝ) < 11) (by norm_num : (11 : ℝ) ≤ 16) |>.trans ?_)
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      · have hnp : ¬ IsPrimePow 12 :=
          not_isPrimePow_of_mul_coprime (a := 4) (b := 3) (by norm_num) (by norm_num) (by decide) rfl
        simp [ArithmeticFunction.vonMangoldt_apply, hnp]
      · simp only [show ¬(13 = 2 ∨ 13 = 4 ∨ 13 = 8 ∨ 13 = 16) by decide,
          show ¬(13 = 3 ∨ 13 = 9) by decide, show (13 : ℕ) ≠ 5 by decide,
          show (13 : ℕ) ≠ 7 by decide, show (13 = 11 ∨ 13 = 13) by decide, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by norm_num : (0 : ℝ) < 13) (by norm_num : (13 : ℝ) ≤ 16) |>.trans ?_)
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      · have hnp : ¬ IsPrimePow 14 :=
          not_isPrimePow_of_mul_coprime (a := 2) (b := 7) (by norm_num) (by norm_num) (by decide) rfl
        simp [ArithmeticFunction.vonMangoldt_apply, hnp]
      · have hnp : ¬ IsPrimePow 15 :=
          not_isPrimePow_of_mul_coprime (a := 3) (b := 5) (by norm_num) (by norm_num) (by decide) rfl
        simp [ArithmeticFunction.vonMangoldt_apply, hnp]
      · have h16 : ArithmeticFunction.vonMangoldt 16 = Real.log 2 := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
        simp [h16]
    refine (Finset.sum_le_sum h_zero).trans ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    linarith [Real.log_two_lt_d9, log_three_lt, log_five_lt, log_seven_lt]
  have htail : (∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + 17) : ℝ) / ((k + 17 : ℕ) : ℝ) ^ 2) ≤ 0.236 := by
    calc (∑' k : ℕ, (ArithmeticFunction.vonMangoldt (k + 17) : ℝ) / ((k + 17 : ℕ) : ℝ) ^ 2)
        ≤ (Real.log (16 : ℝ) + 1) / 16 := by
          refine Real.tsum_le_of_sum_range_le
            (fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) fun N => ?_
          calc ∑ k ∈ Finset.range N, (ArithmeticFunction.vonMangoldt (k + 17) : ℝ) / ((k + 17 : ℕ) : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.range N, Real.log ((k + 17 : ℕ) : ℝ) / ((k + 17 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _)
        _ ≤ ∑ k ∈ Finset.range N,
              ((Real.log ((k + 16 : ℕ) : ℝ) + 1) / ((k + 16 : ℕ) : ℝ) -
                (Real.log ((k + 17 : ℕ) : ℝ) + 1) / ((k + 17 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 := log_div_sq_telescope (n := k + 17) (by omega)
            have h17 : k + 17 - 1 = k + 16 := by omega
            rwa [h17] at h1
        _ = (Real.log (16 : ℝ) + 1) / 16 - (Real.log ((N + 16 : ℕ) : ℝ) + 1) / ((N + 16 : ℕ) : ℝ) := by
            have h := Finset.sum_range_sub' (fun k => (Real.log ((k + 16 : ℕ) : ℝ) + 1) / ((k + 16 : ℕ) : ℝ)) N
            have hsum_eq : (∑ k ∈ Finset.range N,
                ((Real.log ((k + 16 : ℕ) : ℝ) + 1) / ((k + 16 : ℕ) : ℝ) -
                  (Real.log ((k + 17 : ℕ) : ℝ) + 1) / ((k + 17 : ℕ) : ℝ))) =
                ∑ k ∈ Finset.range N,
                  ((Real.log ((k + 16 : ℕ) : ℝ) + 1) / ((k + 16 : ℕ) : ℝ) -
                    (Real.log ((k + 1 + 16 : ℕ) : ℝ) + 1) / ((k + 1 + 16 : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk : k + 17 = k + 1 + 16 := by omega
              rw [hk]
            rw [hsum_eq, h]
            norm_num
        _ ≤ (Real.log (16 : ℝ) + 1) / 16 := by
            have : 0 ≤ (Real.log ((N + 16 : ℕ) : ℝ) + 1) / ((N + 16 : ℕ) : ℝ) := by
              have h16 : (1 : ℝ) ≤ ((N + 16 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 16)
              exact div_nonneg (add_nonneg (Real.log_nonneg h16) zero_le_one) (by positivity)
            linarith
      _ ≤ 0.236 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
          norm_num
          linarith [Real.log_two_lt_d9]
  linarith

private lemma norm_logDeriv_LFunction_two_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖logDeriv χ.LFunction 2‖ ≤ 0.75 := by
  have hre : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hL : LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) 2 =
      -logDeriv χ.LFunction 2 := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hre, χ.LFunction_eq_LSeries hre, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hre
  rw [← norm_neg (logDeriv χ.LFunction 2), ← hL]
  have hsum : Summable (fun n : ℕ => ‖LSeries.term
      (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    (χ.LSeriesSummable_twist_vonMangoldt (s := (2 : ℂ)) hre).norm
  have hterm : ∀ n : ℕ, ‖LSeries.term
      (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.norm_term_eq, if_neg hn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))]
      simp only [Complex.re_ofNat, Real.rpow_two]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (χ.norm_le_one _))
        (sq_nonneg _)
  have hsum2 : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) := by
    have hL1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1)
      (s := (2 : ℂ)) hre).norm
    refine Summable.of_nonneg_of_le
      (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) (fun n => ?_) hL1
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, MulChar.one_apply, one_mul,
        Complex.norm_real, Complex.norm_natCast, norm_pow]
      norm_num
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc ‖LSeries (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) 2‖
      ≤ ∑' n : ℕ, ‖LSeries.term
          (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := hsum.tsum_le_tsum hterm hsum2
    _ ≤ 0.75 := tsum_vonMangoldt_div_sq_le

private lemma re_logDeriv_gammaFactor_two_le {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (logDeriv (DirichletCharacter.gammaFactor χ) 2).re ≤ -0.51 := by
  rw [DirichletCountIdentity.logDeriv_gammaFactor_of_re_pos χ (by norm_num)]
  have hlog2 : 0.693 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hgam : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hpi : 1.14 < Real.log Real.pi := log_pi_gt
  by_cases hev : χ.Even
  · simp only [hev, ↓reduceIte]
    rw [show (2 : ℂ) / 2 = 1 by norm_num, Complex.digamma_one]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.ofReal_re, Complex.neg_im, Complex.div_ofNat_im,
      Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    linarith
  · simp only [hev, ↓reduceIte]
    have h12 : Complex.digamma (1 / 2 : ℂ) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
      have hdup := Complex.digamma_two_mul (s := (1 / 2 : ℂ)) (fun m => by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m])
      have hclog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
        rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
      rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
        Complex.digamma_one, hclog2] at hdup
      linear_combination -2 * hdup
    have h32 : Complex.digamma (((2 : ℂ) + 1) / 2) = 2 - Real.eulerMascheroniConstant - 2 * Real.log 2 := by
      have hadd := Complex.digamma_apply_add_one (1 / 2 : ℂ) (fun m => by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m])
      rw [show (1 / 2 : ℂ) + 1 = ((2 : ℂ) + 1) / 2 by ring, h12] at hadd
      rw [hadd]
      push_cast; ring
    rw [h32]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
      Complex.one_re, Complex.ofReal_re, Complex.sub_re, Complex.re_ofNat,
      Complex.neg_im, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_im,
      Complex.sub_im, Complex.im_ofNat, mul_zero, sub_zero, zero_mul]
    linarith

private lemma re_logDeriv_completedLFunction_two_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    (logDeriv (DirichletCharacter.completedLFunction χ) 2).re ≤ 0.24 := by
  have hLne : χ.LFunction 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num)
  rw [DirichletCountIdentity.logDeriv_completed_eq_add_of_re_pos χ hχ1 (by norm_num) hLne,
    Complex.add_re]
  have h1 := (Complex.re_le_norm (logDeriv χ.LFunction 2)).trans (norm_logDeriv_LFunction_two_le χ)
  have h2 := re_logDeriv_gammaFactor_two_le χ
  linarith

/-! ## Part 2: Contour-shift bound for `∑ k2(γ)` -/

noncomputable def k2 (t : ℝ) : ℝ := (3 / 2) / (9 / 4 + t ^ 2)

private noncomputable def hTest (s : ℂ) : ℂ := 1 / (2 - s) + 1 / (1 + s)

private lemma hTest_re_eq_two_k2 {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    (hTest ρ).re = 2 * k2 ρ.im := by
  unfold hTest k2
  have h1 : Complex.normSq (2 - ρ) = 9 / 4 + ρ.im ^ 2 := by
    simp [Complex.normSq_apply, hρ]; ring
  have h2 : Complex.normSq (1 + ρ) = 9 / 4 + ρ.im ^ 2 := by
    simp [Complex.normSq_apply, hρ]; ring
  rw [Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re, h1, h2]
  simp [hρ]; ring

private lemma hTest_symm (s : ℂ) : hTest (1 - s) = hTest s := by
  unfold hTest
  have h1 : (2 : ℂ) - (1 - s) = 1 + s := by ring
  have h2 : (1 : ℂ) + (1 - s) = 2 - s := by ring
  rw [h1, h2, add_comm]

private lemma hTest_conj (s : ℂ) : hTest (conj s) = conj (hTest s) := by
  unfold hTest
  simp [map_add, map_div₀, map_sub, map_one, map_ofNat]

private lemma norm_hTest_le (s : ℂ) (hs1 : 2 ≤ |s.im| ∨ 3 ≤ s.re) :
    ‖hTest s‖ ≤ 15 / (‖s‖ ^ 2 + 1) := by
  have heq : hTest s = 3 / ((2 - s) * (1 + s)) := by
    unfold hTest
    have h2 : (2 : ℂ) - s ≠ 0 := by
      intro h; have : s = 2 := by linear_combination -h
      rcases hs1 with h' | h' <;> simp [this] at h' <;> norm_num at h'
    have h1 : (1 : ℂ) + s ≠ 0 := by
      intro h; have : s = -1 := by linear_combination h
      rcases hs1 with h' | h' <;> simp [this] at h' <;> norm_num at h'
    field_simp [h2, h1]; ring
  rw [heq, norm_div, norm_mul, Complex.norm_ofNat]
  have hpos : 0 < ‖2 - s‖ * ‖1 + s‖ := by
    rcases hs1 with him | hre
    · have h2 : 2 ≤ ‖2 - s‖ := by
        have := Complex.abs_im_le_norm (2 - s)
        have him' : |(2 - s).im| = |s.im| := by simp [Complex.sub_im]
        rw [him'] at this; exact him.trans this
      have h1 : 2 ≤ ‖1 + s‖ := by
        have := Complex.abs_im_le_norm (1 + s)
        have him' : |(1 + s).im| = |s.im| := by simp [Complex.add_im]
        rw [him'] at this; exact him.trans this
      positivity
    · have h2 : 1 ≤ ‖2 - s‖ := by
        have := Complex.re_le_norm (s - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at this
        rw [norm_sub_rev] at this; linarith
      have h1 : 4 ≤ ‖1 + s‖ := by
        have := Complex.re_le_norm (1 + s)
        simp only [Complex.add_re, Complex.one_re] at this; linarith
      positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  by_cases hs4 : ‖s‖ ≤ 4
  · rcases hs1 with him | hre
    · have h2 : 2 ≤ ‖2 - s‖ := by
        have := Complex.abs_im_le_norm (2 - s)
        have him' : |(2 - s).im| = |s.im| := by simp [Complex.sub_im]
        rw [him'] at this; exact him.trans this
      have h1 : 2 ≤ ‖1 + s‖ := by
        have := Complex.abs_im_le_norm (1 + s)
        have him' : |(1 + s).im| = |s.im| := by simp [Complex.add_im]
        rw [him'] at this; exact him.trans this
      have hmul : 4 ≤ ‖2 - s‖ * ‖1 + s‖ := by nlinarith
      nlinarith [sq_le_sq₀ (norm_nonneg s) (by norm_num : (0 : ℝ) ≤ 4) |>.mpr hs4]
    · have h2 : 1 ≤ ‖2 - s‖ := by
        have := Complex.re_le_norm (s - 2)
        simp only [Complex.sub_re, Complex.re_ofNat] at this
        rw [norm_sub_rev] at this; linarith
      have h1 : 4 ≤ ‖1 + s‖ := by
        have := Complex.re_le_norm (1 + s)
        simp only [Complex.add_re, Complex.one_re] at this; linarith
      have hmul : 4 ≤ ‖2 - s‖ * ‖1 + s‖ := by nlinarith
      nlinarith [sq_le_sq₀ (norm_nonneg s) (by norm_num : (0 : ℝ) ≤ 4) |>.mpr hs4]
  · push Not at hs4
    have ha' : ‖s‖ - 2 ≤ ‖2 - s‖ := by
      have := norm_sub_norm_le s 2
      rw [norm_sub_rev, show ‖(2 : ℂ)‖ = 2 by simp] at this
      linarith
    have hb' : ‖s‖ - 1 ≤ ‖1 + s‖ := by
      have := norm_sub_norm_le s (-1)
      rw [sub_neg_eq_add, add_comm, show ‖(-1 : ℂ)‖ = 1 by simp] at this
      linarith
    have hmul : (‖s‖ - 2) * (‖s‖ - 1) ≤ ‖2 - s‖ * ‖1 + s‖ :=
      mul_le_mul ha' hb' (by linarith) (by positivity)
    nlinarith

private lemma norm_clog_le {w : ℂ} (hw : 1 ≤ ‖w‖) : ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi := by
  have hre : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
  have him : |(Complex.log w).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi w
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = Real.log ‖w‖ + |(Complex.log w).im| := by rw [hre, abs_of_nonneg (Real.log_nonneg hw)]
    _ ≤ Real.log ‖w‖ + Real.pi := by linarith

private lemma norm_logDeriv_gammaFactor_log_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hsre : -(3 / 4 : ℝ) ≤ s.re) (hsim : 2 ≤ |s.im|) :
    ‖logDeriv (DirichletCharacter.gammaFactor χ) s‖ ≤
      (1 / 2) * Real.log Real.pi + (1 / 2) * (Real.log (2 + ‖s‖) + Real.pi + 14) := by
  classical
  have him0 : s.im ≠ 0 := fun h => by rw [h, abs_zero] at hsim; linarith
  rw [DirichletCountIdentity.logDeriv_gammaFactor_of_re_pos_or_im_ne_zero χ (.inr him0)]
  let e : ℂ := if χ.Even then 0 else 1
  let w : ℂ := (s + e) / 2
  have he_eq : (if χ.Even then s / 2 else (s + 1) / 2) = w := by
    dsimp only [w, e]; split_ifs <;> simp
  rw [he_eq]
  have hw_im : 1 ≤ |w.im| := by
    dsimp only [w, e]
    split_ifs <;> simp [Complex.div_ofNat_im, abs_div] <;> linarith
  have hw1_re : 0 < (w + 1).re := by
    dsimp only [w, e]
    split_ifs <;> simp [Complex.div_ofNat_re] <;> linarith
  have hw1_im : 1 / 2 ≤ |(w + 1).im| := by
    rw [Complex.add_im, Complex.one_im, add_zero]; linarith [hw_im]
  have hst := TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hw1_re hw1_im
  have hw_ne : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.natCast_im, neg_zero] at this
    rw [this, abs_zero] at hw_im; linarith
  have hadd := Complex.digamma_apply_add_one w hw_ne
  have hdig : Complex.digamma w =
      (Complex.digamma (w + 1) - Complex.log (w + 1) + (1 / 2 : ℂ) / (w + 1)) +
        Complex.log (w + 1) - (1 / 2 : ℂ) / (w + 1) - w⁻¹ := by
    linear_combination -hadd
  have hw1_norm : 1 ≤ ‖w + 1‖ := by
    have := Complex.abs_im_le_norm (w + 1)
    rw [Complex.add_im, Complex.one_im, add_zero] at this
    linarith [hw_im]
  have hw_norm : 1 ≤ ‖w‖ := hw_im.trans (Complex.abs_im_le_norm w)
  have hlogw1 : ‖Complex.log (w + 1)‖ ≤ Real.log (2 + ‖s‖) + Real.pi := by
    refine (norm_clog_le hw1_norm).trans ?_
    gcongr
    have he1 : ‖e‖ ≤ 1 := by dsimp only [e]; split_ifs <;> simp
    have hw_le : ‖w‖ ≤ (‖s‖ + 1) / 2 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le s e]
    linarith [norm_add_le w 1, norm_one (α := ℂ), norm_nonneg s]
  have h3im : 3 / (w + 1).im ^ 2 ≤ 3 := by
    have : 1 ≤ (w + 1).im ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ (by simpa only [Complex.add_im, Complex.one_im, add_zero] using hw_im)
    exact div_le_self (by norm_num) this
  have hinv1 : ‖(1 / 2 : ℂ) / (w + 1)‖ ≤ 1 / 2 := by
    rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact div_le_self (by norm_num) hw1_norm
  have hinv0 : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw_norm
  have hdig_norm : ‖Complex.digamma w‖ ≤ Real.log (2 + ‖s‖) + Real.pi + 14 := by
    calc ‖Complex.digamma w‖
        ≤ ‖Complex.digamma (w + 1) - Complex.log (w + 1) + (1 / 2 : ℂ) / (w + 1)‖ +
            ‖Complex.log (w + 1)‖ + ‖(1 / 2 : ℂ) / (w + 1)‖ + ‖w⁻¹‖ := by
          rw [hdig]
          have a1 := norm_sub_le ((Complex.digamma (w + 1) - Complex.log (w + 1) +
            (1 / 2 : ℂ) / (w + 1)) + Complex.log (w + 1) - (1 / 2 : ℂ) / (w + 1)) w⁻¹
          have a2 := norm_sub_le ((Complex.digamma (w + 1) - Complex.log (w + 1) +
            (1 / 2 : ℂ) / (w + 1)) + Complex.log (w + 1)) ((1 / 2 : ℂ) / (w + 1))
          have a3 := norm_add_le (Complex.digamma (w + 1) - Complex.log (w + 1) +
            (1 / 2 : ℂ) / (w + 1)) (Complex.log (w + 1))
          linarith
      _ ≤ 3 + (Real.log (2 + ‖s‖) + Real.pi) + 1 / 2 + 1 := by linarith [hst]
      _ ≤ _ := by linarith
  calc ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma w‖
      ≤ ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.digamma w‖ := norm_add_le _ _
    _ = (1 / 2) * Real.log Real.pi + (1 / 2) * ‖Complex.digamma w‖ := by
        rw [norm_mul, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
          Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    _ ≤ _ := by linarith

private lemma norm_logDeriv_completed_right_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    ∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ s : ℂ, 7 / 4 ≤ s.re →
      (2 ≤ |s.im| → ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤
        Real.log (2 + ‖s‖) + C1) ∧
      ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤ C2 * (1 + ‖s‖) := by
  classical
  obtain ⟨CL, hCL, hLbd⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ (σ := 7 / 4) (by norm_num)
  obtain ⟨CD, hCD, hDbd⟩ := GoldbachR581.norm_digamma_le_linear_of_half_le_re
  let C1 := CL + (1 / 2) * Real.log Real.pi + (1 / 2) * (Real.pi + 14)
  let C2 := CL + (1 / 2) * Real.log Real.pi + CD
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  refine ⟨C1, C2, by positivity, by positivity, fun s hsre => ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hLne : χ.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by linarith)
  have hsplit := DirichletCountIdentity.logDeriv_completed_eq_add_of_re_pos χ hχ1 hs0 hLne
  constructor
  · intro hsim
    have h1 := hLbd s hsre
    have h2 := norm_logDeriv_gammaFactor_log_le χ (by linarith) hsim
    have hlog0 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    dsimp only [C1]; linarith
  · have him0 : 0 < s.re ∨ s.im ≠ 0 := Or.inl hs0
    rw [hsplit, DirichletCountIdentity.logDeriv_gammaFactor_of_re_pos χ hs0]
    let e : ℂ := if χ.Even then 0 else 1
    let w : ℂ := (s + e) / 2
    have he_eq : (if χ.Even then s / 2 else (s + 1) / 2) = w := by
      dsimp only [w, e]; split_ifs <;> simp
    rw [he_eq]
    have hw_re : 1 / 2 ≤ w.re := by
      dsimp only [w, e]; split_ifs <;> simp [Complex.div_ofNat_re] <;> linarith
    have hw_norm : 1 + ‖w‖ ≤ 2 * (1 + ‖s‖) := by
      have he1 : ‖e‖ ≤ 1 := by dsimp only [e]; split_ifs <;> simp
      have hw_le : ‖w‖ ≤ (‖s‖ + 1) / 2 := by
        dsimp only [w]; rw [norm_div, Complex.norm_ofNat]; linarith [norm_add_le s e]
      linarith [norm_nonneg s]
    have hD : ‖Complex.digamma w‖ ≤ CD * (2 * (1 + ‖s‖)) :=
      (hDbd w hw_re).trans (mul_le_mul_of_nonneg_left hw_norm hCD)
    have hG : ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma w‖ ≤
        (1 / 2) * Real.log Real.pi + CD * (1 + ‖s‖) := by
      calc ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma w‖
          ≤ ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ)‖ + ‖(1 / 2 : ℂ) * Complex.digamma w‖ := norm_add_le _ _
        _ = (1 / 2) * Real.log Real.pi + (1 / 2) * ‖Complex.digamma w‖ := by
            rw [norm_mul, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
              Complex.norm_real, Real.norm_of_nonneg hpi0]
        _ ≤ _ := by linarith
    have hs1 : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    calc ‖logDeriv χ.LFunction s + (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma w)‖
        ≤ ‖logDeriv χ.LFunction s‖ + ‖-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) + (1 / 2 : ℂ) * Complex.digamma w‖ :=
          norm_add_le _ _
      _ ≤ CL + ((1 / 2) * Real.log Real.pi + CD * (1 + ‖s‖)) := add_le_add (hLbd s hsre) hG
      _ ≤ (CL + (1 / 2) * Real.log Real.pi) * (1 + ‖s‖) + CD * (1 + ‖s‖) := by
          have hCLpi : 0 ≤ CL + (1 / 2) * Real.log Real.pi := add_nonneg hCL (mul_nonneg (by norm_num) hpi0)
          nlinarith [hs1, hCLpi]
      _ = C2 * (1 + ‖s‖) := by dsimp only [C2]; ring

private lemma exists_good_horizontal_edges_completed {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 4 ≤ |k| → ∃ t ∈ Icc k (k + 1),
      (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
        DirichletCharacter.completedLFunction χ ((x : ℂ) + t * I) ≠ 0) ∧
      (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
        ‖logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + t * I)‖ ≤
          C * (1 + |t|) * (1 + Real.log (2 + |t|))) := by
  obtain ⟨ε, hε, hchoose⟩ := GoldbachR581.exists_dirichlet_height_inverse_log_separated hχ
  obtain ⟨BL, hBL, hleft⟩ := GoldbachR581.exists_norm_logDeriv_left_horizontal hχ (-(3 / 4))
  obtain ⟨A, hA, hA'⟩ := GoldbachR581.exists_polynomial_bound_entireDirichletL_on_jensen_circles χ
  obtain ⟨l, hl, hl'⟩ := GoldbachR581.exists_pos_le_norm_entireDirichletL_on_two χ
  obtain ⟨D, hD, hD'⟩ := GoldbachR581.exists_norm_logDeriv_le_of_separated_disk
  let B0 := |Real.log (A / l)| + 4
  let CL_bd := BL * 3 + 2 * (D * B0 + 1) * (1 + 2 / ε) + 20
  let C := CL_bd + 20
  have hB0 : 0 ≤ B0 := by dsimp only [B0]; positivity
  have hCL_bd : 0 ≤ CL_bd := by dsimp only [CL_bd]; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun k hk => ?_⟩
  obtain ⟨t, ht, hsep⟩ := hchoose (-(3 / 4)) 2 k (by linarith)
  have hkk : |k| ≤ |t| + 1 := by
    have hl1 := abs_add_le (k - t) t
    rw [sub_add_cancel] at hl1
    have hkt : |k - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  have ht3 : 3 ≤ |t| := by linarith
  have ht2 : 2 ≤ |t| := by linarith
  let δ := ε / Real.log (2 + |k|)
  have hlogk : 0 < Real.log (2 + |k|) := Real.log_pos (by linarith)
  have hδ : 0 < δ := div_pos hε hlogk
  have hnz : ∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
      DirichletCharacter.completedLFunction χ ((x : ℂ) + t * I) ≠ 0 := by
    intro x hx
    by_cases hx0 : x ≤ 0
    · exact DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero hχ hχ1 (by simp; exact hx0)
    · by_cases hx1 : 1 ≤ x
      · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; exact hx1)
      · push Not at hx0 hx1
        have hord0 : GoldbachR581.dirichletOrder χ ((x : ℂ) + t * I) = 0 := by
          by_contra ho
          have h' := hsep ((x : ℂ) + t * I) (by simp; exact ⟨hx.1, hx.2.trans (by norm_num)⟩) ho
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add, sub_self,
            abs_zero] at h'
          exact hδ.not_ge h'
        have hLa : AnalyticAt ℂ χ.LFunction ((x : ℂ) + t * I) :=
          (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
        have hLnz : χ.LFunction ((x : ℂ) + t * I) ≠ 0 := by
          intro hz
          have hpos : analyticOrderAt χ.LFunction ((x : ℂ) + t * I) ≠ 0 :=
            hLa.analyticOrderAt_ne_zero.mpr hz
          have hspec := GoldbachR581.dirichletOrder_spec χ ((x : ℂ) + t * I)
          rw [hLa.meromorphicOrderAt_eq, hord0] at hspec
          exact hpos (by simpa [ENat.map_eq_top_iff] using hspec.symm)
        have hs0 : (x : ℂ) + t * I ≠ 0 := fun h => by
          have := congrArg Complex.re h; simp at this; linarith
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)] at hLnz
        exact left_ne_zero_of_mul hLnz
  refine ⟨t, ht, hnz, fun x hx => ?_⟩
  have hsplit : logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + t * I) =
      logDeriv χ.LFunction ((x : ℂ) + t * I) +
        logDeriv (DirichletCharacter.gammaFactor χ) ((x : ℂ) + t * I) := by
    apply DirichletCountIdentity.logDeriv_completed_eq_add_of_re_pos_or_im_ne_zero χ hχ1
    · right; simp; intro h; rw [h, abs_zero] at ht2; linarith
    · have htne : t ≠ 0 := fun h => by rw [h, abs_zero] at ht2; linarith
      have hs0 : (x : ℂ) + t * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; exact htne this
      have hcnz := hnz x hx
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (.inl hs0)]
      exact div_ne_zero hcnz (DirichletCountIdentity.gammaFactor_ne_zero_of_re_pos_or_im_ne_zero χ
        (.inr (by simp; exact htne)))
  have hnorm_s : ‖(x : ℂ) + t * I‖ ≤ 2 + |t| := by
    have hxabs : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc ‖(x : ℂ) + t * I‖ ≤ ‖(x : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |t| := by simp [Complex.norm_real]
      _ ≤ 2 + |t| := by linarith
  have hG : ‖logDeriv (DirichletCharacter.gammaFactor χ) ((x : ℂ) + t * I)‖ ≤
      19 + (1 / 2) * Real.log (4 + |t|) := by
    have hg := norm_logDeriv_gammaFactor_log_le χ (s := (x : ℂ) + t * I)
      (by simp; exact hx.1) (by simp; exact ht2)
    have hlogpi : (1 / 2) * Real.log Real.pi ≤ 1 := by
      have : Real.pi < Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]
      linarith [(Real.log_lt_iff_lt_exp Real.pi_pos).mpr this]
    have hpi32 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
    have hlog_le : Real.log (2 + ‖(x : ℂ) + t * I‖) ≤ Real.log (4 + |t|) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hL : ‖logDeriv χ.LFunction ((x : ℂ) + t * I)‖ ≤
      (BL * 3 + 2 * (D * B0 + 1) * (1 + 2 / ε)) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
    have h1t : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg _)
    have hlog2t : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h1log : 1 ≤ 1 + Real.log (2 + |t|) := by linarith
    rcases le_or_gt x (-1 / 4) with hxl | hxr
    · have hb := hleft ((x : ℂ) + t * I) (by simp; exact hx.1) (by simp; exact hxl) (by simp; linarith [ht2])
      have h1s : 1 + ‖(x : ℂ) + t * I‖ ≤ 3 * (1 + |t|) := by linarith [abs_nonneg t]
      calc ‖logDeriv χ.LFunction ((x : ℂ) + t * I)‖
          ≤ BL * (3 * (1 + |t|)) := hb.trans (mul_le_mul_of_nonneg_left h1s hBL)
        _ = (BL * 3) * (1 + |t|) * 1 := by ring
        _ ≤ (BL * 3 + 2 * (D * B0 + 1) * (1 + 2 / ε)) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
            gcongr; linarith [show 0 ≤ 2 * (D * B0 + 1) * (1 + 2 / ε) by positivity]
    · let c := GoldbachR581.verticalPoint 2 t
      let z := GoldbachR581.verticalPoint x t
      have hz_eq : z = (x : ℂ) + t * I := rfl
      let qv := 2 + |t|
      let M := A * qv ^ 3
      have hqv : 1 ≤ qv := by dsimp only [qv]; linarith [abs_nonneg t]
      have hqv0 : 0 < qv := by linarith
      have hM : 1 ≤ M := hA.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hqv))
      have hcn : 0 < ‖GoldbachR581.entireDirichletL χ c‖ := hl.trans_le (hl' t)
      have hclose : z ∈ Metric.closedBall c (9 / 4) := by
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hsub : z - c = ((x - 2 : ℝ) : ℂ) := by
          simp [z, c, GoldbachR581.verticalPoint]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hxr], by linarith [hx.2]⟩
      have him (v : ℂ) (hv : v ∈ Metric.closedBall c (5 / 2)) : v.im ≠ 0 := by
        have hs := Complex.abs_im_le_norm (v - c)
        have hcim : c.im = t := GoldbachR581.verticalPoint_im _ _
        intro he; rw [Complex.sub_im, hcim, he, zero_sub, abs_neg] at hs
        rw [Metric.mem_closedBall, Complex.dist_eq] at hv; linarith
      have hsep' (u : ℂ) (hu : u ∈ Metric.closedBall c (5 / 2))
          (ho : meromorphicOrderAt (GoldbachR581.entireDirichletL χ) u ≠ 0) : δ ≤ ‖z - u‖ := by
        have huim := him u hu
        have hu1 : u ≠ 1 := fun e => huim (by simp [e])
        rw [GoldbachR581.meromorphicOrderAt_entireDirichletL χ hu1] at ho
        have ho' : GoldbachR581.dirichletOrder χ u ≠ 0 := fun he => ho (by rw [he]; rfl)
        have hre_u : u.re ∈ Icc (-(3 / 4 : ℝ)) 2 := by
          have hs := Complex.abs_re_le_norm (u - c)
          have hcre : c.re = 2 := GoldbachR581.verticalPoint_re _ _
          rw [Metric.mem_closedBall, Complex.dist_eq] at hu
          rw [Complex.sub_re, hcre, abs_le] at hs
          exact ⟨by linarith, by
            by_contra hgt; push Not at hgt
            have h0 : GoldbachR581.dirichletOrder χ u = 0 :=
              GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ (by linarith) (.inl hu1)
            exact ho' h0⟩
        have hs := Complex.abs_im_le_norm (z - u)
        rw [Complex.sub_im, show z.im = t from GoldbachR581.verticalPoint_im _ _] at hs
        exact (hsep u hre_u ho').trans hs
      have hlz := hD' (GoldbachR581.analyticAt_entireDirichletL χ) (norm_pos_iff.mp hcn) hM
        (hA' t) hclose hδ hsep'
      have hlog_bd : 1 + Real.log (M / ‖GoldbachR581.entireDirichletL χ c‖) ≤ B0 * qv := by
        have hA0 : 0 < A := by linarith
        have hLe : Real.log (M / ‖GoldbachR581.entireDirichletL χ c‖) ≤ Real.log (M / l) :=
          Real.log_le_log (div_pos (by linarith) hcn) (div_le_div_of_nonneg_left (by linarith) hl (hl' t))
        have hcomp : Real.log (M / l) = Real.log (A / l) + 3 * Real.log qv := by
          dsimp only [M]
          rw [mul_comm A, mul_div_assoc, Real.log_mul (pow_ne_zero _ hqv0.ne') (div_ne_zero hA0.ne' hl.ne'),
            Real.log_pow]; ring
        rw [hcomp] at hLe
        dsimp only [B0]
        nlinarith [Real.log_le_sub_one_of_pos hqv0, le_abs_self (Real.log (A / l)),
          mul_nonneg (abs_nonneg (Real.log (A / l))) (sub_nonneg.mpr hqv)]
      have hzin := Metric.closedBall_subset_closedBall (by norm_num : (9 / 4 : ℝ) ≤ 5 / 2) hclose
      have hnzE : GoldbachR581.entireDirichletL χ z ≠ 0 := by
        apply ((GoldbachR581.analyticAt_entireDirichletL χ z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mp
        by_contra h
        have he := hsep' z hzin h
        simp [not_le.mpr hδ] at he
      have hL_ent : ‖logDeriv χ.LFunction z‖ ≤ ‖logDeriv (GoldbachR581.entireDirichletL χ) z‖ + 1 := by
        rw [GoldbachR581.entireDirichletL, if_neg hχ1]; exact le_add_of_nonneg_right zero_le_one
      have hlog_cmp : Real.log (2 + |k|) ≤ 2 * Real.log (2 + |t|) := by
        have h2k : 2 + |k| ≤ (2 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
        have := Real.log_le_log (by positivity) h2k
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have h1δ : 1 + 1 / δ ≤ (1 + 2 / ε) * (1 + Real.log (2 + |t|)) := by
        change 1 + 1 / (ε / Real.log (2 + |k|)) ≤ _
        rw [one_div_div]
        have h2 : Real.log (2 + |k|) / ε ≤ (2 / ε) * Real.log (2 + |t|) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hlog_cmp hε.le
        nlinarith [mul_nonneg (show 0 ≤ 2 / ε by positivity) hlog2t]
      have hq_le : qv ≤ 2 * (1 + |t|) := by dsimp only [qv]; linarith [abs_nonneg t]
      have hhlz : ‖logDeriv χ.LFunction z‖ ≤ (D * B0 * qv) * (1 + 1 / δ) + 1 := by
        have h1 : ‖logDeriv (GoldbachR581.entireDirichletL χ) z‖ ≤ D * (B0 * qv) * (1 + 1 / δ) :=
          hlz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd hD) (by positivity))
        linarith [hL_ent]
      have hfin : (D * B0 * qv) * (1 + 1 / δ) + 1 ≤
          2 * (D * B0 + 1) * (1 + 2 / ε) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
        have h_mul : D * B0 * qv * (1 + 1 / δ) ≤
            2 * (D * B0) * (1 + 2 / ε) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
          calc D * B0 * qv * (1 + 1 / δ)
              ≤ D * B0 * (2 * (1 + |t|)) * ((1 + 2 / ε) * (1 + Real.log (2 + |t|))) := by
                gcongr
            _ = 2 * (D * B0) * (1 + 2 / ε) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by ring
        have h1_le : 1 ≤ 2 * 1 * (1 + 2 / ε) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
          have h2ε : 1 ≤ 1 + 2 / ε := le_add_of_nonneg_right (by positivity)
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + 2 / ε) (by positivity : 0 ≤ 1 + |t|)]
        linarith
      refine hhlz.trans (hfin.trans ?_)
      have hBL0 : 0 ≤ BL * 3 := by positivity
      gcongr
      linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1t : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg _)
  have hlog2t : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have h1log : 1 ≤ 1 + Real.log (2 + |t|) := by linarith
  have hlog4t : Real.log (4 + |t|) ≤ 2 * Real.log (2 + |t|) := by
    have h4 : 4 + |t| ≤ (2 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
    have := Real.log_le_log (by positivity) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hG2 : 19 + (1 / 2) * Real.log (4 + |t|) ≤ 20 * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
    nlinarith
  have hL2 : (BL * 3 + 2 * (D * B0 + 1) * (1 + 2 / ε)) * (1 + |t|) * (1 + Real.log (2 + |t|)) ≤
      CL_bd * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
    gcongr
    dsimp only [CL_bd]; linarith
  have hsum_bd : ‖logDeriv χ.LFunction ((x : ℂ) + t * I)‖ +
      ‖logDeriv (DirichletCharacter.gammaFactor χ) ((x : ℂ) + t * I)‖ ≤
      (CL_bd + 20) * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
    linarith
  simpa only [C] using hsum_bd

private lemma poisson_integral_le {a c d : ℝ} (ha : 0 < a) (hcd : c ≤ d) :
    ∫ y in c..d, a / (a ^ 2 + y ^ 2) ≤ Real.pi := by
  have hd : ∀ y ∈ [[c, d]], HasDerivAt (fun y : ℝ => Real.arctan (y / a)) (a / (a ^ 2 + y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => y / a) (1 / a) y :=
      (hasDerivAt_id y).div_const a
    have h2 := (Real.hasDerivAt_arctan (y / a)).comp y h1
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hc : Continuous (fun y : ℝ => a / (a ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2))
      fun y => (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg y)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two (d / a)
  have h2 := Real.neg_pi_div_two_lt_arctan (c / a)
  linarith

private lemma continuous_deriv_completedLFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) :
    Continuous (deriv (DirichletCharacter.completedLFunction χ)) :=
  (DirichletCharacter.differentiable_completedLFunction hχ1).deriv.continuous

private lemma continuousOn_completedLogDeriv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (f : ℝ → ℂ) (hf : Continuous f)
    (s : Set ℝ) (hnz : ∀ x ∈ s, DirichletCharacter.completedLFunction χ (f x) ≠ 0) :
    ContinuousOn (fun x => logDeriv (DirichletCharacter.completedLFunction χ) (f x)) s := by
  have h1 : Continuous (fun x => deriv (DirichletCharacter.completedLFunction χ) (f x)) :=
    (continuous_deriv_completedLFunction hχ1).comp hf
  have h2 : Continuous (fun x => DirichletCharacter.completedLFunction χ (f x)) :=
    (DirichletCharacter.differentiable_completedLFunction hχ1).continuous.comp hf
  simp only [logDeriv_apply]
  exact h1.continuousOn.div h2.continuousOn hnz

private lemma continuousOn_hTest (f : ℝ → ℂ) (hf : Continuous f) (s : Set ℝ)
    (hne1 : ∀ x ∈ s, (2 : ℂ) - f x ≠ 0) (hne2 : ∀ x ∈ s, (1 : ℂ) + f x ≠ 0) :
    ContinuousOn (fun x => hTest (f x)) s := by
  have hsub1 : Continuous (fun x => (2 : ℂ) - f x) := continuous_const.sub hf
  have hadd1 : Continuous (fun x => (1 : ℂ) + f x) := continuous_const.add hf
  have h1 : ContinuousOn (fun x => (1 : ℂ) / ((2 : ℂ) - f x)) s :=
    (continuousOn_const : ContinuousOn (fun _ => (1 : ℂ)) s).div hsub1.continuousOn hne1
  have h2 : ContinuousOn (fun x => (1 : ℂ) / ((1 : ℂ) + f x)) s :=
    (continuousOn_const : ContinuousOn (fun _ => (1 : ℂ)) s).div hadd1.continuousOn hne2
  unfold hTest
  exact h1.add h2

private noncomputable def rectF {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  logDeriv (DirichletCharacter.completedLFunction χ) s * hTest s

private lemma left_vertical_edge_re_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) (c d : ℝ) (hcd : c ≤ d) :
    -∫ y in c..d, (rectF χ (-(3 / 4 : ℂ) + y * I)).re =
      Real.log q * (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re) +
        ∫ y in c..d, (rectF χ ((7 / 4 : ℂ) + y * I)).re := by
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  have hpt : ∀ y : ℝ, -(rectF χ (-(3 / 4 : ℂ) + y * I)).re =
      Real.log q * (hTest ((7 / 4 : ℂ) + y * I)).re + (rectF χ ((7 / 4 : ℂ) + y * I)).re := by
    intro y
    have h1_eq : 1 - (-(3 / 4 : ℂ) + y * I) = conj ((7 / 4 : ℂ) + y * I) := by
      apply Complex.ext <;> simp [map_ofNat] <;> norm_num
    have hnz : DirichletCharacter.completedLFunction χ⁻¹ (1 - (-(3 / 4 : ℂ) + y * I)) ≠ 0 :=
      DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl hχ1')
        (by rw [h1_eq, Complex.conj_re]; simp; norm_num)
    have hLD := DirichletCountIdentity.logDeriv_completedLFunction_one_sub hχ hχ1 hnz
    rw [h1_eq, DirichletCountIdentity.logDeriv_completedLFunction_conj χ⁻¹ hχ1' ((7 / 4 : ℂ) + y * I),
      inv_inv] at hLD
    have hT_eq : hTest (-(3 / 4 : ℂ) + y * I) = conj (hTest ((7 / 4 : ℂ) + y * I)) := by
      rw [← hTest_symm, h1_eq, hTest_conj]
    have hunf1 : rectF χ (-(3 / 4 : ℂ) + y * I) =
        logDeriv (DirichletCharacter.completedLFunction χ) (-(3 / 4 : ℂ) + y * I) *
          hTest (-(3 / 4 : ℂ) + y * I) := rfl
    have hunf2 : rectF χ ((7 / 4 : ℂ) + y * I) =
        logDeriv (DirichletCharacter.completedLFunction χ) ((7 / 4 : ℂ) + y * I) *
          hTest ((7 / 4 : ℂ) + y * I) := rfl
    rw [hunf1, hunf2, hLD, hT_eq]
    have hc_re : (conj (logDeriv (DirichletCharacter.completedLFunction χ) ((7 / 4 : ℂ) + y * I)) *
        conj (hTest ((7 / 4 : ℂ) + y * I))).re =
        (logDeriv (DirichletCharacter.completedLFunction χ) ((7 / 4 : ℂ) + y * I) *
          hTest ((7 / 4 : ℂ) + y * I)).re := by
      rw [← map_mul, Complex.conj_re]
    simp only [sub_mul, neg_mul, Complex.sub_re, Complex.neg_re, hc_re]
    have hre_q : ((Real.log q : ℂ) * conj (hTest ((7 / 4 : ℂ) + y * I))).re =
        Real.log q * (hTest ((7 / 4 : ℂ) + y * I)).re := by
      rw [Complex.re_ofReal_mul, Complex.conj_re]
    rw [hre_q]
    ring
  rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr fun y _ => hpt y]
  have hne1 : ∀ y : ℝ, (2 : ℂ) - ((7 / 4 : ℂ) + y * I) ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hne2 : ∀ y : ℝ, (1 : ℂ) + ((7 / 4 : ℂ) + y * I) ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hy : Continuous (fun y : ℝ => (7 / 4 : ℂ) + (y : ℂ) * I) := by fun_prop
  have hcont_h_on : ContinuousOn (fun y : ℝ => hTest ((7 / 4 : ℂ) + y * I)) (Icc c d) :=
    continuousOn_hTest _ hy (Icc c d) (fun y _ => hne1 y) (fun y _ => hne2 y)
  have hcont_h : IntervalIntegrable (fun y : ℝ => (hTest ((7 / 4 : ℂ) + y * I)).re) volume c d :=
    (Complex.continuous_re.comp_continuousOn hcont_h_on).intervalIntegrable_of_Icc hcd
  have hiF : IntervalIntegrable (fun y : ℝ => (rectF χ ((7 / 4 : ℂ) + y * I)).re) volume c d := by
    refine ContinuousOn.intervalIntegrable_of_Icc hcd ?_
    have hld := continuousOn_completedLogDeriv χ hχ1 _ hy (Icc c d)
      (fun y _ => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num))
    exact Complex.continuous_re.comp_continuousOn (ContinuousOn.mul hld hcont_h_on)
  rw [intervalIntegral.integral_add (hcont_h.const_mul _) hiF,
    intervalIntegral.integral_const_mul]

private lemma intervalIntegrable_rectF_horiz {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (t : ℝ)
    (hnz : ∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
      DirichletCharacter.completedLFunction χ ((x : ℂ) + t * I) ≠ 0) :
    IntervalIntegrable (fun x : ℝ => rectF χ ((x : ℂ) + t * I)) volume (-(3 / 4)) (7 / 4) := by
  refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
  have hx_cont : Continuous (fun x : ℝ => (x : ℂ) + t * I) := by fun_prop
  have hld := continuousOn_completedLogDeriv χ hχ1 _ hx_cont (Icc (-(3 / 4)) (7 / 4)) hnz
  have hne1 : ∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4), (2 : ℂ) - ((x : ℂ) + t * I) ≠ 0 := fun x hx h => by
    have := congrArg Complex.re h; simp at this; linarith [(Set.mem_Icc.mp hx).2]
  have hne2 : ∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4), (1 : ℂ) + ((x : ℂ) + t * I) ≠ 0 := fun x hx h => by
    have := congrArg Complex.re h; simp at this; linarith [(Set.mem_Icc.mp hx).1]
  exact ContinuousOn.mul hld (continuousOn_hTest _ hx_cont (Icc (-(3 / 4)) (7 / 4)) hne1 hne2)

private lemma continuousOn_rectF_vert {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (σ c d : ℝ)
    (hσ1 : σ ≠ 2) (hσ2 : σ ≠ -1)
    (hnz : ∀ y : ℝ, DirichletCharacter.completedLFunction χ ((σ : ℂ) + y * I) ≠ 0) :
    ContinuousOn (fun y : ℝ => rectF χ ((σ : ℂ) + y * I)) (Icc c d) := by
  have hy_cont : Continuous (fun y : ℝ => (σ : ℂ) + y * I) := by fun_prop
  have hld := continuousOn_completedLogDeriv χ hχ1 _ hy_cont (Icc c d) (fun y _ => hnz y)
  have hne1 : ∀ y ∈ Icc c d, (2 : ℂ) - ((σ : ℂ) + y * I) ≠ 0 := fun y _ h => by
    have := congrArg Complex.re h; simp at this; exact hσ1 (by linarith)
  have hne2 : ∀ y ∈ Icc c d, (1 : ℂ) + ((σ : ℂ) + y * I) ≠ 0 := fun y _ h => by
    have := congrArg Complex.re h; simp at this; exact hσ2 (by linarith)
  exact ContinuousOn.mul hld (continuousOn_hTest _ hy_cont (Icc c d) hne1 hne2)

private lemma intervalIntegrable_rectF_vert {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (σ c d : ℝ) (hcd : c ≤ d)
    (hσ1 : σ ≠ 2) (hσ2 : σ ≠ -1)
    (hnz : ∀ y : ℝ, DirichletCharacter.completedLFunction χ ((σ : ℂ) + y * I) ≠ 0) :
    IntervalIntegrable (fun y : ℝ => rectF χ ((σ : ℂ) + y * I)) volume c d :=
  (continuousOn_rectF_vert χ hχ1 σ c d hσ1 hσ2 hnz).intervalIntegrable_of_Icc hcd

private lemma right_shift_rect_id (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g {s : ℂ | 1 < s.re})
    (n : ℕ) (hn10 : 10 ≤ n) (c d : ℝ) (hc_le : c ≤ -(n : ℝ)) (hd_ge : (n : ℝ) ≤ d) :
    (∫ y in c..d, (g ((7 / 4 : ℂ) + y * I) * hTest ((7 / 4 : ℂ) + y * I)).re) =
      2 * Real.pi * (g 2).re +
        (∫ x in (7 / 4 : ℝ)..n, (g ((x : ℂ) + c * I) * hTest ((x : ℂ) + c * I)).im) -
        (∫ x in (7 / 4 : ℝ)..n, (g ((x : ℂ) + d * I) * hTest ((x : ℂ) + d * I)).im) +
        (∫ y in c..d, (g ((n : ℂ) + y * I) * hTest ((n : ℂ) + y * I)).re) := by
  let F : ℂ → ℂ := fun s => g s * hTest s
  have hc_neg : c ≤ -10 := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hd_pos : 10 ≤ d := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hn10_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  have hcd_le : c ≤ d := hc_neg.trans (by linarith)
  have hre_74 : ((7 / 4 : ℝ) : ℂ) = (7 / 4 : ℂ) := by norm_num
  let z1 : ℂ := (7 / 4 : ℂ) + c * I
  let w1 : ℂ := (n : ℂ) + d * I
  let U1 : Set ℂ := {s : ℂ | 1 < s.re}
  have hU1 : IsOpen U1 := isOpen_lt continuous_const Complex.continuous_re
  have hz1re : z1.re = (7 / 4 : ℝ) := by simp [z1]
  have hw1re : w1.re = (n : ℝ) := by simp [w1]
  have hz1im : z1.im = c := by simp [z1]
  have hw1im : w1.im = d := by simp [w1]
  have hsubU1 : [[z1.re, w1.re]] ×ℂ [[z1.im, w1.im]] ⊆ U1 := by
    intro s hs
    rw [Complex.mem_reProdIm, hz1re, hw1re, Set.uIcc_of_le (by linarith)] at hs
    change 1 < s.re; linarith [(Set.mem_Icc.mp hs.1).1]
  have hg1_diff : DifferentiableOn ℂ (fun s : ℂ => g s * (1 / (1 + s))) U1 := by
    refine hg.mul ?_
    intro s hs
    have hs1 : 1 < s.re := hs
    have h1s : (1 : ℂ) + s ≠ 0 := fun h => by
      have := congrArg Complex.re h
      rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    exact ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_const 1).add differentiableAt_id) h1s).differentiableWithinAt
  have hrect1_b : TernaryGoldbach.Explicit.rectInt (fun s => g s * (1 / (1 + s))) z1 w1 = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun s => g s * (1 / (1 + s))) z1 w1 (hg1_diff.mono hsubU1)
  have hrect1_a : TernaryGoldbach.Explicit.rectInt (fun s => g s * (1 / (2 - s))) z1 w1 =
      -(2 * Real.pi * I * g 2) := by
    have hcongr_a : TernaryGoldbach.Explicit.rectInt (fun s => g s * (1 / (2 - s))) z1 w1 =
        TernaryGoldbach.Explicit.rectInt (fun s => (-g) s * (s - 2)⁻¹) z1 w1 := by
      refine TernaryGoldbach.Explicit.rectInt_congr
        (fun x => by dsimp only [Pi.neg_apply]; rw [one_div, show (2 : ℂ) - ((x : ℂ) + z1.im * I) = -(((x : ℂ) + z1.im * I) - 2) by ring, inv_neg]; ring)
        (fun x => by dsimp only [Pi.neg_apply]; rw [one_div, show (2 : ℂ) - ((x : ℂ) + w1.im * I) = -(((x : ℂ) + w1.im * I) - 2) by ring, inv_neg]; ring)
        (fun y => by dsimp only [Pi.neg_apply]; rw [one_div, show (2 : ℂ) - ((w1.re : ℂ) + y * I) = -(((w1.re : ℂ) + y * I) - 2) by ring, inv_neg]; ring)
        (fun y => by dsimp only [Pi.neg_apply]; rw [one_div, show (2 : ℂ) - ((z1.re : ℂ) + y * I) = -(((z1.re : ℂ) + y * I) - 2) by ring, inv_neg]; ring)
    rw [hcongr_a, TernaryGoldbach.Explicit.rectInt_mul_inv_sub hU1 hsubU1 hg.neg
      (by rw [hz1re]; simp; norm_num) (by rw [hw1re]; simp; exact_mod_cast (by omega : 2 < n))
      (by rw [hz1im]; simp; linarith) (by rw [hw1im]; simp; linarith)]
    simp only [Pi.neg_apply]; ring
  have hi_a : TernaryGoldbach.Explicit.RectIntegrable (fun s => g s * (1 / (2 - s))) z1 w1 := by
    have hx_c : Continuous (fun x : ℝ => (x : ℂ) + c * I) := by fun_prop
    have hx_d : Continuous (fun x : ℝ => (x : ℂ) + d * I) := by fun_prop
    have hy_n : Continuous (fun y : ℝ => (n : ℂ) + y * I) := by fun_prop
    have hy_74 : Continuous (fun y : ℝ => (7 / 4 : ℂ) + y * I) := by fun_prop
    have hc_one : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Icc (7 / 4) n) := continuousOn_const
    have hc_one_cd : ContinuousOn (fun _ : ℝ => (1 : ℂ)) (Icc c d) := continuousOn_const
    have hcontL1 : ContinuousOn (fun x : ℝ => g ((x : ℂ) + c * I)) (Icc (7 / 4) n) :=
      hg.continuousOn.comp hx_c.continuousOn fun x hx => by
        change 1 < ((x : ℂ) + c * I).re; simp; linarith [hx.1]
    have hcontL2 : ContinuousOn (fun x : ℝ => g ((x : ℂ) + d * I)) (Icc (7 / 4) n) :=
      hg.continuousOn.comp hx_d.continuousOn fun x hx => by
        change 1 < ((x : ℂ) + d * I).re; simp; linarith [hx.1]
    have hcontL3 : ContinuousOn (fun y : ℝ => g ((n : ℂ) + y * I)) (Icc c d) :=
      hg.continuousOn.comp hy_n.continuousOn fun y _ => by
        change 1 < ((n : ℂ) + y * I).re; simp; linarith
    have hcontL4 : ContinuousOn (fun y : ℝ => g ((7 / 4 : ℂ) + y * I)) (Icc c d) :=
      hg.continuousOn.comp hy_74.continuousOn fun y _ => by
        change 1 < ((7 / 4 : ℂ) + y * I).re; simp; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hz1re, hw1re, hz1im]
      exact (ContinuousOn.mul hcontL1 (hc_one.div (continuous_const.sub hx_c).continuousOn
        fun x _ h => by have := congrArg Complex.im h; simp at this; linarith)).intervalIntegrable_of_Icc (by linarith)
    · rw [hz1re, hw1re, hw1im]
      exact (ContinuousOn.mul hcontL2 (hc_one.div (continuous_const.sub hx_d).continuousOn
        fun x _ h => by have := congrArg Complex.im h; simp at this; linarith)).intervalIntegrable_of_Icc (by linarith)
    · rw [hw1re, hz1im, hw1im]
      exact (ContinuousOn.mul hcontL3 (hc_one_cd.div (continuous_const.sub hy_n).continuousOn
        fun y _ h => by have := congrArg Complex.re h; simp at this; linarith)).intervalIntegrable_of_Icc hcd_le
    · rw [hz1re, hz1im, hw1im]
      have hi4' : IntervalIntegrable (fun y : ℝ => g ((7 / 4 : ℂ) + y * I) * (1 / (2 - ((7 / 4 : ℂ) + y * I)))) volume c d :=
        (ContinuousOn.mul hcontL4 (hc_one_cd.div (continuous_const.sub hy_74).continuousOn
          fun y _ h => by have := congrArg Complex.re h; simp at this; norm_num at this)).intervalIntegrable_of_Icc hcd_le
      simpa [hre_74] using hi4'
  have hi_b : TernaryGoldbach.Explicit.RectIntegrable (fun s => g s * (1 / (1 + s))) z1 w1 :=
    TernaryGoldbach.Explicit.rectIntegrable_of_continuousOn (hg1_diff.continuousOn.mono hsubU1)
  have hF_split : ∀ s : ℂ, F s = g s * (1 / (2 - s)) + g s * (1 / (1 + s)) :=
    fun s => mul_add (g s) (1 / (2 - s)) (1 / (1 + s))
  have hrect1_F : TernaryGoldbach.Explicit.rectInt F z1 w1 = -(2 * Real.pi * I * g 2) := by
    have hcongr_F : TernaryGoldbach.Explicit.rectInt F z1 w1 =
        TernaryGoldbach.Explicit.rectInt (fun s => g s * (1 / (2 - s)) + g s * (1 / (1 + s))) z1 w1 := by
      refine TernaryGoldbach.Explicit.rectInt_congr
        (fun _ => hF_split _) (fun _ => hF_split _) (fun _ => hF_split _) (fun _ => hF_split _)
    rw [hcongr_F, TernaryGoldbach.Explicit.rectInt_add' hi_a hi_b, hrect1_a, hrect1_b, add_zero]
  have hrect1_im_eq : (TernaryGoldbach.Explicit.rectInt F z1 w1).im =
      (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + c * I)).im) -
      (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + d * I)).im) +
      (∫ y in c..d, (F ((n : ℂ) + y * I)).re) -
      (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) := by
    have hi_sum := hi_a.add hi_b
    have hi_F : TernaryGoldbach.Explicit.RectIntegrable F z1 w1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hi_sum.1.congr fun x _ => (hF_split _).symm
      · exact hi_sum.2.1.congr fun x _ => (hF_split _).symm
      · exact hi_sum.2.2.1.congr fun y _ => (hF_split _).symm
      · exact hi_sum.2.2.2.congr fun y _ => (hF_split _).symm
    have c1 : (∫ x in z1.re..w1.re, F ((x : ℂ) + z1.im * I)).im =
        ∫ x in z1.re..w1.re, (F ((x : ℂ) + z1.im * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hi_F.1).symm
    have c2 : (∫ x in z1.re..w1.re, F ((x : ℂ) + w1.im * I)).im =
        ∫ x in z1.re..w1.re, (F ((x : ℂ) + w1.im * I)).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hi_F.2.1).symm
    have c3 : (∫ y in z1.im..w1.im, F ((w1.re : ℂ) + y * I)).re =
        ∫ y in z1.im..w1.im, (F ((w1.re : ℂ) + y * I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hi_F.2.2.1).symm
    have c4 : (∫ y in z1.im..w1.im, F ((z1.re : ℂ) + y * I)).re =
        ∫ y in z1.im..w1.im, (F ((z1.re : ℂ) + y * I)).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hi_F.2.2.2).symm
    unfold TernaryGoldbach.Explicit.rectInt
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im,
      c1, c2, smul_eq_mul, smul_eq_mul,
      show ∀ a : ℂ, (I * a).im = a.re from fun a => by simp,
      show ∀ a : ℂ, (I * a).im = a.re from fun a => by simp,
      c3, c4, hz1re, hw1re, hz1im, hw1im, hre_74]
    norm_cast
  have hLHS_im : (-(2 * Real.pi * I * g 2)).im = -2 * Real.pi * (g 2).re := by
    simp [Complex.mul_im, Complex.mul_re]
  have heq := congrArg Complex.im hrect1_F
  rw [hrect1_im_eq, hLHS_im] at heq
  dsimp only [F] at heq
  linarith

private lemma right_shift_id {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    (n : ℕ) (hn10 : 10 ≤ n) (c d : ℝ) (hc_le : c ≤ -(n : ℝ)) (hd_ge : (n : ℝ) ≤ d) :
    (∫ y in c..d, (rectF χ ((7 / 4 : ℂ) + y * I)).re) =
      2 * Real.pi * (logDeriv (DirichletCharacter.completedLFunction χ) 2).re +
        (∫ x in (7 / 4 : ℝ)..n, (rectF χ ((x : ℂ) + c * I)).im) -
        (∫ x in (7 / 4 : ℝ)..n, (rectF χ ((x : ℂ) + d * I)).im) +
        (∫ y in c..d, (rectF χ ((n : ℂ) + y * I)).re) := by
  have hΛ_diff : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    DirichletCharacter.differentiable_completedLFunction hχ1
  have hlogΛ_diff : DifferentiableOn ℂ (logDeriv (DirichletCharacter.completedLFunction χ)) {s : ℂ | 1 < s.re} :=
    DifferentiableOn.div hΛ_diff.deriv.differentiableOn hΛ_diff.differentiableOn
      (fun s hs => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (le_of_lt hs))
  exact right_shift_rect_id _ hlogΛ_diff n hn10 c d hc_le hd_ge

private lemma right_shift_bound {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1)
    {CR1 CR2 : ℝ} (hCR1 : 0 ≤ CR1) (hCR2 : 0 ≤ CR2)
    (hright : ∀ s : ℂ, 7 / 4 ≤ s.re →
      (2 ≤ |s.im| → ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤
        Real.log (2 + ‖s‖) + CR1) ∧
      ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤ CR2 * (1 + ‖s‖))
    (n : ℕ) (hn10 : 10 ≤ n) (c d : ℝ)
    (hnc_le : -(n : ℝ) - 1 ≤ c) (hc_le : c ≤ -(n : ℝ))
    (hd_ge : (n : ℝ) ≤ d) (hd_le : d ≤ (n : ℝ) + 1) :
    (∫ y in c..d, (rectF χ ((7 / 4 : ℂ) + y * I)).re) / (2 * Real.pi) ≤
      (logDeriv (DirichletCharacter.completedLFunction χ) 2).re +
        ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) := by
  let Λfn := DirichletCharacter.completedLFunction χ
  let F : ℂ → ℂ := rectF χ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc_neg : c ≤ -10 := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hd_pos : 10 ≤ d := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hcd_le : c ≤ d := hc_neg.trans (by linarith)
  have h_id := right_shift_id hχ1 n hn10 c d hc_le hd_ge
  have h_bot_top : ∀ t ∈ ({c, d} : Finset ℝ),
      |∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + t * I)).im| ≤
        (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ)) := by
    intro t ht
    have ht_bd : (n : ℝ) ≤ |t| ∧ |t| ≤ (n : ℝ) + 1 := by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨by rw [abs_of_nonpos (by linarith)]; linarith, by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · rw [Finset.mem_singleton] at ht'; subst ht'
        exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (7 / 4 : ℝ)) (b := n)
      (C := (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2))
      (fun x hx => ?_)).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hx
      rw [Real.norm_eq_abs]
      refine (Complex.abs_im_le_norm _).trans ?_
      have hunf : F ((x : ℂ) + t * I) = logDeriv Λfn ((x : ℂ) + t * I) * hTest ((x : ℂ) + t * I) := rfl
      rw [hunf, norm_mul]
      have hnorm_s : ‖(x : ℂ) + t * I‖ ≤ 4 * ((n : ℝ) + 1) := by
        have hxabs : |x| ≤ n := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        calc ‖(x : ℂ) + t * I‖ ≤ ‖(x : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
          _ = |x| + |t| := by simp [Complex.norm_real]
          _ ≤ n + (n + 1) := by linarith
          _ ≤ 4 * ((n : ℝ) + 1) := by linarith
      have hLD := (hright ((x : ℂ) + t * I) (by simp; exact hx.1.le)).1
        (by simp; linarith [ht_bd.1, show (10 : ℝ) ≤ n by exact_mod_cast hn10])
      have hpos2 : (0 : ℝ) < 2 + ‖(x : ℂ) + t * I‖ := by positivity
      have hle2 : 2 + ‖(x : ℂ) + t * I‖ ≤ 2 + 4 * ((n : ℝ) + 1) := by linarith [hnorm_s]
      have hLD' : ‖logDeriv Λfn ((x : ℂ) + t * I)‖ ≤ Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1 :=
        hLD.trans (add_le_add (Real.log_le_log hpos2 hle2) le_rfl)
      have hh : ‖hTest ((x : ℂ) + t * I)‖ ≤ 15 / (n : ℝ) ^ 2 := by
        have hh1 := norm_hTest_le ((x : ℂ) + t * I) (.inl (by
          simp; linarith [ht_bd.1, show (10 : ℝ) ≤ n by exact_mod_cast hn10]))
        have hns : (n : ℝ) ^ 2 ≤ ‖(x : ℂ) + t * I‖ ^ 2 + 1 := by
          have him : |t| ≤ ‖(x : ℂ) + t * I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + t * I); simpa using this
          have := pow_le_pow_left₀ hn_pos.le (ht_bd.1.trans him) 2
          linarith
        exact hh1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hns)
      exact mul_le_mul hLD' hh (norm_nonneg _) (by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
        positivity)
    · have hlen : |(n : ℝ) - 7 / 4| ≤ (n : ℝ) := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hlog_nonneg : 0 ≤ Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1 := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
        linarith
      calc (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2) * |(n : ℝ) - 7 / 4|
          ≤ (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2) * (n : ℝ) := by
            gcongr
        _ = (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ)) := by
            field_simp
  have h_right_edge : |∫ y in c..d, (F ((n : ℂ) + y * I)).re| ≤
      (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (60 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by
    have hcont_r : ContinuousOn (fun y : ℝ => (F ((n : ℂ) + y * I)).re) (Icc c d) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_rectF_vert χ hχ1 (n : ℝ) c d
        (by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10])
        (by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10])
        (fun y => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; linarith)))
    have hint_c_m2 : IntervalIntegrable (fun y : ℝ => (F ((n : ℂ) + y * I)).re) volume c (-2) :=
      (hcont_r.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hint_m2_2 : IntervalIntegrable (fun y : ℝ => (F ((n : ℂ) + y * I)).re) volume (-2) 2 :=
      (hcont_r.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by norm_num)
    have hint_2_d : IntervalIntegrable (fun y : ℝ => (F ((n : ℂ) + y * I)).re) volume 2 d :=
      (hcont_r.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hsplit_r : (∫ y in c..d, (F ((n : ℂ) + y * I)).re) =
        (∫ y in c..(-2 : ℝ), (F ((n : ℂ) + y * I)).re) +
        (∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re) +
        (∫ y in (2 : ℝ)..d, (F ((n : ℂ) + y * I)).re) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_c_m2.trans hint_m2_2) hint_2_d,
        ← intervalIntegral.integral_add_adjacent_intervals hint_c_m2 hint_m2_2]
    have h_far : ∀ a b : ℝ, a ≤ b → c ≤ a → b ≤ d → (∀ y ∈ Icc a b, 2 ≤ |y|) →
        |∫ y in a..b, (F ((n : ℂ) + y * I)).re| ≤
          |b - a| * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2)) := by
      intro a b hab hca hbd hfar
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2))
        (fun y hy => ?_)).trans_eq (mul_comm _ _)
      rw [Set.uIoc_of_le hab] at hy
      have hy_cc : y ∈ Icc a b := Set.Ioc_subset_Icc_self hy
      have hy_cd : |y| ≤ (n : ℝ) + 1 := abs_le.mpr ⟨by linarith [hy_cc.1], by linarith [hy_cc.2]⟩
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      have hunf : F ((n : ℂ) + y * I) = logDeriv Λfn ((n : ℂ) + y * I) * hTest ((n : ℂ) + y * I) := rfl
      rw [hunf, norm_mul]
      have hnorm_s : ‖(n : ℂ) + y * I‖ ≤ 4 * ((n : ℝ) + 1) := by
        calc ‖(n : ℂ) + y * I‖ ≤ ‖(n : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
          _ = (n : ℝ) + |y| := by simp [Complex.norm_real]
          _ ≤ 4 * ((n : ℝ) + 1) := by linarith
      have hLD := (hright ((n : ℂ) + y * I) (by simp; linarith)).1 (by simp; exact hfar y hy_cc)
      have hpos2 : (0 : ℝ) < 2 + ‖(n : ℂ) + y * I‖ := by positivity
      have hle2 : 2 + ‖(n : ℂ) + y * I‖ ≤ 2 + 4 * ((n : ℝ) + 1) := by linarith [hnorm_s]
      have hLD' : ‖logDeriv Λfn ((n : ℂ) + y * I)‖ ≤ Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1 :=
        hLD.trans (add_le_add (Real.log_le_log hpos2 hle2) le_rfl)
      have hh : ‖hTest ((n : ℂ) + y * I)‖ ≤ 15 / (n : ℝ) ^ 2 := by
        have hh1 := norm_hTest_le ((n : ℂ) + y * I) (.inr (by simp; linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]))
        have hns : (n : ℝ) ^ 2 ≤ ‖(n : ℂ) + y * I‖ ^ 2 + 1 := by
          have hre : (n : ℝ) ≤ ‖(n : ℂ) + y * I‖ := by
            have := Complex.re_le_norm ((n : ℂ) + y * I); simpa using this
          have := pow_le_pow_left₀ hn_pos.le hre 2
          linarith
        exact hh1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hns)
      exact mul_le_mul hLD' hh (norm_nonneg _) (by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
        positivity)
    have hb1 := h_far c (-2) (by linarith) le_rfl (by linarith) (fun y hy => by
      rw [abs_of_nonpos (by linarith [hy.2])]; linarith [hy.2])
    have hb3 := h_far 2 d (by linarith) (by linarith) le_rfl (fun y hy => by
      rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.1])
    have hb2 : |∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re| ≤
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2)
        (C := CR2 * (1 + 2 * ((n : ℝ) + 1)) * (15 / (n : ℝ) ^ 2))
        (fun y hy => ?_)).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hy
        have hy_abs : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        rw [Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        have hunf : F ((n : ℂ) + y * I) = logDeriv Λfn ((n : ℂ) + y * I) * hTest ((n : ℂ) + y * I) := rfl
        rw [hunf, norm_mul]
        have hnorm_s : ‖(n : ℂ) + y * I‖ ≤ 2 * ((n : ℝ) + 1) := by
          calc ‖(n : ℂ) + y * I‖ ≤ ‖(n : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
            _ = (n : ℝ) + |y| := by simp [Complex.norm_real]
            _ ≤ 2 * ((n : ℝ) + 1) := by linarith
        have hLD := (hright ((n : ℂ) + y * I) (by simp; linarith)).2
        have hLD' : ‖logDeriv Λfn ((n : ℂ) + y * I)‖ ≤ CR2 * (1 + 2 * ((n : ℝ) + 1)) :=
          hLD.trans (mul_le_mul_of_nonneg_left (by linarith) hCR2)
        have hh : ‖hTest ((n : ℂ) + y * I)‖ ≤ 15 / (n : ℝ) ^ 2 := by
          have hh1 := norm_hTest_le ((n : ℂ) + y * I) (.inr (by simp; linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]))
          have hns : (n : ℝ) ^ 2 ≤ ‖(n : ℂ) + y * I‖ ^ 2 + 1 := by
            have hre : (n : ℝ) ≤ ‖(n : ℂ) + y * I‖ := by
              have := Complex.re_le_norm ((n : ℂ) + y * I); simpa using this
            have := pow_le_pow_left₀ hn_pos.le hre 2
            linarith
          exact hh1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hns)
        exact mul_le_mul hLD' hh (norm_nonneg _) (by positivity)
      · rw [show |(2 : ℝ) - -2| = 4 by norm_num]; ring
    have hlen13 : |(-2 : ℝ) - c| + |d - 2| ≤ 4 * (n : ℝ) := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
    have hlog_nonneg : 0 ≤ Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
      linarith
    rw [hsplit_r]
    calc |((∫ y in c..(-2 : ℝ), (F ((n : ℂ) + y * I)).re) +
          (∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re)) +
          (∫ y in (2 : ℝ)..d, (F ((n : ℂ) + y * I)).re)|
        ≤ |∫ y in c..(-2 : ℝ), (F ((n : ℂ) + y * I)).re| +
          |∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re| +
          |∫ y in (2 : ℝ)..d, (F ((n : ℂ) + y * I)).re| := by
            have a1 := abs_add_le ((∫ y in c..(-2 : ℝ), (F ((n : ℂ) + y * I)).re) +
              (∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re)) (∫ y in (2 : ℝ)..d, (F ((n : ℂ) + y * I)).re)
            have a2 := abs_add_le (∫ y in c..(-2 : ℝ), (F ((n : ℂ) + y * I)).re)
              (∫ y in (-2 : ℝ)..2, (F ((n : ℂ) + y * I)).re)
            linarith
      _ ≤ (|(-2 : ℝ) - c| + |d - 2|) * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by linarith
      _ ≤ (4 * (n : ℝ)) * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ) ^ 2)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by gcongr
      _ = (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (60 / (n : ℝ)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by
          congr 1; field_simp; ring
  have h_all : |(∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) - 2 * Real.pi * (logDeriv Λfn 2).re| ≤
      (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (90 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) := by
    have hdiff_eq : (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) - 2 * Real.pi * (logDeriv Λfn 2).re =
        (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + c * I)).im) -
        (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + d * I)).im) +
        (∫ y in c..d, (F ((n : ℂ) + y * I)).re) := by linarith [h_id]
    rw [hdiff_eq]
    have b1 := h_bot_top c (Finset.mem_insert_self _ _)
    have b2 := h_bot_top d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have a1 := abs_add_le ((∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + c * I)).im) -
        (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + d * I)).im)) (∫ y in c..d, (F ((n : ℂ) + y * I)).re)
    have a2 := abs_sub_le (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + c * I)).im) 0
        (∫ x in (7 / 4 : ℝ)..n, (F ((x : ℂ) + d * I)).im)
    simp only [sub_zero, zero_sub, abs_neg] at a2
    have hsum : (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ)) +
        (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (15 / (n : ℝ)) +
        (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (60 / (n : ℝ)) =
        (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (90 / (n : ℝ)) := by ring
    linarith [h_right_edge, hsum]
  have h2pi_ge : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by positivity)]
  have hsub_le := (le_abs_self _).trans h_all
  have herr_pos : 0 ≤ (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
      CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
    positivity
  have hcomp : (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (90 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2) ≤
      ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) * 6 := by
    have h1 : 0 ≤ (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) / (n : ℝ) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + 4 * ((n : ℝ) + 1))
      positivity
    have h2 : 0 ≤ CR2 * (1 + 2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 2 := by positivity
    calc (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (90 / (n : ℝ)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (60 / (n : ℝ) ^ 2)
        = 90 * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) / (n : ℝ)) +
          60 * (CR2 * (1 + 2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 2) := by ring
      _ ≤ 900 * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) / (n : ℝ)) +
          180 * (CR2 * (1 + 2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 2) := by linarith
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_left h2pi_ge herr_pos
  have hsub' : (∫ y in c..d, (rectF χ ((7 / 4 : ℂ) + y * I)).re) -
      2 * Real.pi * (logDeriv (DirichletCharacter.completedLFunction χ) 2).re ≤
      ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) * (2 * Real.pi) := by
    simpa only [F, Λfn] using hsub_le.trans (hcomp.trans hm)
  linarith [hsub']

private lemma logq_vertical_term_le (q : ℕ) (hq : 1 ≤ q) (c d : ℝ) (hcd_le : c ≤ d) :
    Real.log q * (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re) / (2 * Real.pi) ≤ Real.log q := by
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hpt_h : ∀ y : ℝ, (hTest ((7 / 4 : ℂ) + y * I)).re =
      (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + y ^ 2) + (11 / 4 : ℝ) / ((11 / 4 : ℝ) ^ 2 + y ^ 2) := by
    intro y
    unfold hTest
    have n1 : Complex.normSq (2 - ((7 / 4 : ℂ) + y * I)) = (1 / 4 : ℝ) ^ 2 + y ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have n2 : Complex.normSq (1 + ((7 / 4 : ℂ) + y * I)) = (11 / 4 : ℝ) ^ 2 + y ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re, n1, n2]
    simp; ring
  have hc1 : Continuous (fun y : ℝ => (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2))
      fun y => (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < (1 / 4) ^ 2) (sq_nonneg y)).ne'
  have hc2 : Continuous (fun y : ℝ => (11 / 4 : ℝ) / ((11 / 4 : ℝ) ^ 2 + y ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2))
      fun y => (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < (11 / 4) ^ 2) (sq_nonneg y)).ne'
  have hint_eq : (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re) =
      (∫ y in c..d, (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + y ^ 2)) +
      (∫ y in c..d, (11 / 4 : ℝ) / ((11 / 4 : ℝ) ^ 2 + y ^ 2)) := by
    rw [intervalIntegral.integral_congr fun y _ => hpt_h y,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have h2pi : (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re) ≤ 2 * Real.pi := by
    rw [hint_eq]
    linarith [poisson_integral_le (by norm_num : (0 : ℝ) < 1 / 4) hcd_le,
      poisson_integral_le (by norm_num : (0 : ℝ) < 11 / 4) hcd_le]
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h2pi hlogq0

private lemma sum_k2_step
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1)
    (Z0 : Finset ℂ) (hZ0 : ∀ s ∈ Z0, 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0)
    {CH : ℝ} (hCH : 0 ≤ CH)
    (_hhoriz : ∀ k : ℝ, 4 ≤ |k| → ∃ t ∈ Icc k (k + 1),
      (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
        DirichletCharacter.completedLFunction χ ((x : ℂ) + t * I) ≠ 0) ∧
      (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
        ‖logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + t * I)‖ ≤
          CH * (1 + |t|) * (1 + Real.log (2 + |t|))))
    {CR1 CR2 : ℝ} (hCR1 : 0 ≤ CR1) (hCR2 : 0 ≤ CR2)
    (hright : ∀ s : ℂ, 7 / 4 ≤ s.re →
      (2 ≤ |s.im| → ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤
        Real.log (2 + ‖s‖) + CR1) ∧
      ‖logDeriv (DirichletCharacter.completedLFunction χ) s‖ ≤ CR2 * (1 + ‖s‖))
    (R0 : ℝ) (hR0_ge : ∀ ρ ∈ Z0, |ρ.im| + 10 ≤ R0)
    (hpick : ∀ n : ℕ, 5 ≤ n →
      ∃ c ∈ Icc (-(n : ℝ) - 1) (-(n : ℝ)), ∃ d ∈ Icc (n : ℝ) ((n : ℝ) + 1),
        (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
          DirichletCharacter.completedLFunction χ ((x : ℂ) + c * I) ≠ 0 ∧
          ‖logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + c * I)‖ ≤
            CH * (1 + |c|) * (1 + Real.log (2 + |c|))) ∧
        (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
          DirichletCharacter.completedLFunction χ ((x : ℂ) + d * I) ≠ 0 ∧
          ‖logDeriv (DirichletCharacter.completedLFunction χ) ((x : ℂ) + d * I)‖ ≤
            CH * (1 + |d|) * (1 + Real.log (2 + |d|))))
    (n : ℕ) (hnR : R0 ≤ n) (hn10 : 10 ≤ n) :
    (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (2 * k2 ρ.im)) ≤
      Real.log q + 2 * (logDeriv (DirichletCharacter.completedLFunction χ) 2).re +
        (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) +
        2 * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
          CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) := by
  classical
  let Λfn := DirichletCharacter.completedLFunction χ
  have hΛ_diff : Differentiable ℂ Λfn := DirichletCharacter.differentiable_completedLFunction hχ1
  have hΛ_ana : AnalyticOnNhd ℂ Λfn Set.univ := fun z _ => hΛ_diff.analyticAt z
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hn5 : 5 ≤ n := by omega
  obtain ⟨c, hc_mem, d, hd_mem, hc_prop, hd_prop⟩ := hpick n hn5
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc_le : c ≤ -(n : ℝ) := hc_mem.2
  have hnc_le : -(n : ℝ) - 1 ≤ c := hc_mem.1
  have hd_ge : (n : ℝ) ≤ d := hd_mem.1
  have hd_le : d ≤ (n : ℝ) + 1 := hd_mem.2
  have hc_neg : c ≤ -10 := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  have hd_pos : 10 ≤ d := by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10]
  let z0 : ℂ := -(3 / 4 : ℂ) + c * I
  let w0 : ℂ := (7 / 4 : ℂ) + d * I
  let Rbox : ℝ := 2 * (d - c + 10)
  have hRbox : 0 < Rbox := by dsimp only [Rbox]; linarith
  have hzre : z0.re = -(3 / 4 : ℝ) := by simp [z0]
  have hwre : w0.re = (7 / 4 : ℝ) := by simp [w0]
  have hzim : z0.im = c := by simp [z0]
  have hwim : w0.im = d := by simp [w0]
  have hrect : [[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]] ⊆ Metric.ball (5 / 4 : ℂ) (Rbox / 2) := by
    intro u hu
    rw [Complex.mem_reProdIm, hzre, hwre, hzim, hwim, Set.uIcc_of_le (by norm_num),
      Set.uIcc_of_le (by linarith)] at hu
    rw [Metric.mem_ball, dist_eq_norm]
    have hre : |u.re - 5 / 4| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hu.1.1, hu.1.2]
    have him : |u.im| ≤ max (-c) d := by
      rw [abs_le]; constructor <;> linarith [hu.2.1, hu.2.2, le_max_left (-c) d, le_max_right (-c) d]
    have hnorm : ‖u - (5 / 4 : ℂ)‖ ≤ |u.re - 5 / 4| + |u.im| := by
      simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (u - (5 / 4 : ℂ))
    have hmax : max (-c) d ≤ d - c := max_le (by linarith) (by linarith)
    dsimp only [Rbox]; linarith
  have hsides : TernaryGoldbach.Explicit.NoZerosOnSides Λfn z0 w0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hzre, hwre, Set.uIcc_of_le (by norm_num)] at hx
      simpa [hzim] using (hc_prop x hx).1
    · intro x hx
      rw [hzre, hwre, Set.uIcc_of_le (by norm_num)] at hx
      simpa [hwim] using (hd_prop x hx).1
    · intro y _
      rw [hwre]
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num)
    · intro y _
      rw [hzre]
      exact DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero hχ hχ1 (by simp; norm_num)
  let Uopen : Set ℂ := {s : ℂ | -(1 : ℝ) < s.re} ∩ {s : ℂ | s.re < 2}
  have hUopen : IsOpen Uopen :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsubU : [[z0.re, w0.re]] ×ℂ [[z0.im, w0.im]] ⊆ Uopen := by
    intro u hu
    rw [Complex.mem_reProdIm, hzre, hwre, Set.uIcc_of_le (by norm_num)] at hu
    have hu1 : -(3 / 4 : ℝ) ≤ u.re := (Set.mem_Icc.mp hu.1).1
    have hu2 : u.re ≤ 7 / 4 := (Set.mem_Icc.mp hu.1).2
    exact ⟨by change -(1 : ℝ) < u.re; linarith, by change u.re < 2; linarith⟩
  have hhdiff : DifferentiableOn ℂ hTest Uopen := by
    intro s hs
    have hs1 : -(1 : ℝ) < s.re := hs.1
    have hs2 : s.re < 2 := hs.2
    have h2 : (2 : ℂ) - s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h1 : (1 : ℂ) + s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (((differentiableAt_const (1 : ℂ)).div ((differentiableAt_const 2).sub differentiableAt_id) h2).add
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_const 1).add differentiableAt_id) h1)).differentiableWithinAt
  have hri := TernaryGoldbach.Explicit.rectInt_logDeriv_mul hΛ_diff hRbox
    (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by norm_num))
    (by rw [hzre, hwre]; norm_num) (by rw [hzim, hwim]; linarith) hrect hsides
    hUopen hsubU hhdiff
  let Zrect := (TernaryGoldbach.Explicit.zerosIn Λfn (5 / 4 : ℂ) Rbox (Rbox / 2)).filter
    (fun u => z0.re < u.re ∧ u.re < w0.re ∧ z0.im < u.im ∧ u.im < w0.im)
  -- Every `ρ ∈ Z0` is in `Zrect`
  have hZ0_sub : Z0 ⊆ Zrect := by
    intro ρ hρ
    obtain ⟨h0, h1, hL0⟩ := hZ0 ρ hρ
    have hρ0 : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have hΛ0 : Λfn ρ = 0 := by
      have heq := (eq_div_iff (DirichletCountIdentity.gammaFactor_ne_zero_of_re_pos χ h0)).mp
        (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (.inl hρ0))
      rw [hL0, zero_mul] at heq; exact heq.symm
    have him_bd : |ρ.im| < min (-c) d := by
      have := hR0_ge ρ hρ
      have hnr : (|ρ.im| + 10 : ℝ) ≤ n := this.trans hnR
      exact lt_min (by linarith) (by linarith)
    have hball : ‖ρ - (5 / 4 : ℂ)‖ < Rbox / 2 := by
      have hre : |ρ.re - 5 / 4| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith
      have hnorm : ‖ρ - (5 / 4 : ℂ)‖ ≤ |ρ.re - 5 / 4| + |ρ.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (ρ - (5 / 4 : ℂ))
      dsimp only [Rbox]
      linarith [lt_of_lt_of_le him_bd (min_le_right (-c) d)]
    have hsb : ρ ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hmem_zin : ρ ∈ TernaryGoldbach.Explicit.zerosIn Λfn (5 / 4 : ℂ) Rbox (Rbox / 2) := by
      rw [TernaryGoldbach.Explicit.zerosIn, Finset.mem_filter, Set.Finite.mem_toFinset,
        Function.mem_support, TernaryGoldbach.Explicit.divB,
        MeromorphicOn.AnalyticOnNhd.divisor_apply (fun z _ => hΛ_ana z (Set.mem_univ z)) hsb]
      refine ⟨?_, hball⟩
      have hpos := (hΛ_diff.analyticAt ρ).analyticOrderAt_ne_zero.mpr hΛ0
      have hntop : analyticOrderAt Λfn ρ ≠ ⊤ := by
        intro htop
        have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ => hΛ_ana z (Set.mem_univ z)) isPreconnected_univ (Set.mem_univ ρ)
          (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (5 / 4 : ℂ))
        exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1)
          (by simp; norm_num) hz
      intro hdiv0
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
      rw [← hk] at hpos hdiv0
      simp only [ENat.map_natCast, WithTop.untop₀_coe, Nat.cast_eq_zero] at hdiv0
      exact hpos (by rw [hdiv0]; rfl)
    rw [Finset.mem_filter]
    refine ⟨hmem_zin, ?_, ?_, ?_, ?_⟩
    · rw [hzre]; linarith
    · rw [hwre]; linarith
    · rw [hzim]; linarith [(abs_lt.mp (him_bd.trans_le (min_le_left (-c) d))).1]
    · rw [hwim]; linarith [(abs_lt.mp (him_bd.trans_le (min_le_right (-c) d))).2]
  -- Every `u ∈ Zrect` has `u.re = 1/2` and `(divB Λfn ... u).toNat = analyticOrderNatAt χ.LFunction u`
  have hZrect_info : ∀ u ∈ Zrect, 0 < u.re ∧ u.re < 1 ∧ χ.LFunction u = 0 ∧
      (TernaryGoldbach.Explicit.divB Λfn (5 / 4 : ℂ) Rbox u).toNat = analyticOrderNatAt χ.LFunction u := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_mem := TernaryGoldbach.Explicit.mem_zerosIn hu.1
    have hsb : u ∈ Metric.closedBall (5 / 4 : ℂ) Rbox := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hu_mem.1]
    have hdiv := hu_mem.2
    rw [TernaryGoldbach.Explicit.divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hΛ_ana z (Set.mem_univ z)) hsb] at hdiv
    have hcomp0 : Λfn u = 0 := by
      by_contra hne
      exact hdiv (by simp [(hΛ_diff.analyticAt u).analyticOrderAt_eq_zero.mpr hne])
    have hu_pos : 0 < u.re := by
      by_contra hle; push Not at hle
      exact DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero hχ hχ1 hle hcomp0
    have hu_lt1 : u.re < 1 := by
      by_contra hge; push Not at hge
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) hge hcomp0
    have hu0 : u ≠ 0 := fun h => by rw [h] at hu_pos; simp at hu_pos
    have hL0 : χ.LFunction u = 0 := by
      have hcomp0' : DirichletCharacter.completedLFunction χ u = 0 := hcomp0
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ u (.inl hu0), hcomp0', zero_div]
    have hntop : analyticOrderAt Λfn u ≠ ⊤ := by
      intro htop
      have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun z _ => hΛ_ana z (Set.mem_univ z)) isPreconnected_univ (Set.mem_univ u)
        (analyticOrderAt_eq_top.mp htop) (Set.mem_univ (5 / 4 : ℂ))
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1)
        (by simp; norm_num) hz
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
    have hk' : analyticOrderNatAt Λfn u = k := by rw [analyticOrderNatAt, ← hk]; rfl
    refine ⟨hu_pos, hu_lt1, hL0, ?_⟩
    rw [TernaryGoldbach.Explicit.divB, MeromorphicOn.AnalyticOnNhd.divisor_apply
      (fun z _ => hΛ_ana z (Set.mem_univ z)) hsb, ← hk, ENat.map_natCast, WithTop.untop₀_coe, Int.toNat_natCast,
      ← hk', DirichletCountIdentity.analyticOrderNatAt_completed_eq χ hχ1 hu_pos]
  have hZ0_le_rect : (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (2 * k2 ρ.im)) ≤
      (TernaryGoldbach.Explicit.rectInt (rectF χ) z0 w0).im / (2 * Real.pi) := by
    have him_ri := congrArg Complex.im hri
    have hrf : (fun s => logDeriv Λfn s * hTest s) = rectF χ := rfl
    rw [hrf] at him_ri
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    have hsum_im : (2 * Real.pi * I * ∑ u ∈ Zrect,
        ((TernaryGoldbach.Explicit.divB Λfn (5 / 4 : ℂ) Rbox u).toNat : ℂ) * hTest u).im / (2 * Real.pi) =
        ∑ u ∈ Zrect, (analyticOrderNatAt χ.LFunction u : ℝ) * (2 * k2 u.im) := by
      have hI : (2 * Real.pi * I * ∑ u ∈ Zrect,
          ((TernaryGoldbach.Explicit.divB Λfn (5 / 4 : ℂ) Rbox u).toNat : ℂ) * hTest u).im =
          2 * Real.pi * (∑ u ∈ Zrect,
            ((TernaryGoldbach.Explicit.divB Λfn (5 / 4 : ℂ) Rbox u).toNat : ℂ) * hTest u).re := by
        simp [Complex.mul_im, Complex.mul_re]
      rw [hI, mul_div_cancel_left₀ _ h2pi, Complex.re_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hinfo := hZrect_info u hu
      have hre_half := GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ hinfo.1 hinfo.2.1 hinfo.2.2.1
      rw [hinfo.2.2.2]
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      rw [hTest_re_eq_two_k2 hre_half]
    rw [him_ri, hsum_im]
    refine Finset.sum_le_sum_of_subset_of_nonneg hZ0_sub fun u hu _ => ?_
    have : 0 ≤ k2 u.im := by unfold k2; positivity
    positivity
  -- Now decompose `rectInt` into 4 sides
  let F : ℂ → ℂ := rectF χ
  have hre_74 : ((7 / 4 : ℝ) : ℂ) = (7 / 4 : ℂ) := by norm_num
  have hre_m34 : ((-(3 / 4 : ℝ) : ℝ) : ℂ) = -(3 / 4 : ℂ) := by norm_num
  have hcd_le : c ≤ d := hc_neg.trans (by linarith [hd_pos])
  have hrect_im : (TernaryGoldbach.Explicit.rectInt F z0 w0).im =
      (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
      (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im) +
      (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) -
      (∫ y in c..d, (F (-(3 / 4 : ℂ) + y * I)).re) := by
    have hi1 : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + c * I)) volume (-(3 / 4)) (7 / 4) :=
      intervalIntegrable_rectF_horiz χ hχ1 c (fun x hx => (hc_prop x hx).1)
    have hi2 : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + d * I)) volume (-(3 / 4)) (7 / 4) :=
      intervalIntegrable_rectF_horiz χ hχ1 d (fun x hx => (hd_prop x hx).1)
    have hi3 : IntervalIntegrable (fun y : ℝ => F ((7 / 4 : ℂ) + y * I)) volume c d := by
      simpa [hre_74] using intervalIntegrable_rectF_vert χ hχ1 (7 / 4) c d hcd_le
        (by norm_num) (by norm_num)
        (fun y => DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (.inl hχ1) (by simp; norm_num))
    have hi4 : IntervalIntegrable (fun y : ℝ => F (-(3 / 4 : ℂ) + y * I)) volume c d := by
      simpa [hre_m34] using intervalIntegrable_rectF_vert χ hχ1 (-(3 / 4)) c d hcd_le
        (by norm_num) (by norm_num)
        (fun y => DirichletCountIdentity.completedLFunction_ne_zero_of_re_le_zero hχ hχ1 (by simp; norm_num))
    unfold TernaryGoldbach.Explicit.rectInt
    rw [hzre, hwre, hzim, hwim, hre_74, hre_m34]
    rw [Complex.sub_im, Complex.add_im, Complex.sub_im,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi1,
      ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi2,
      smul_eq_mul, smul_eq_mul,
      show ∀ a : ℂ, (I * a).im = a.re from fun a => by simp,
      show ∀ a : ℂ, (I * a).im = a.re from fun a => by simp,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi3,
      ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi4]
    simp only [Complex.imCLM_apply, Complex.reCLM_apply]
  -- Bound the horizontal edges
  have hhoriz_bd : ∀ t ∈ ({c, d} : Finset ℝ),
      |∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + t * I)).im| / (2 * Real.pi) ≤
        (1 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) := by
    intro t ht
    have ht_bd : (n : ℝ) ≤ |t| ∧ |t| ≤ (n : ℝ) + 1 ∧
        ∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4),
          ‖logDeriv Λfn ((x : ℂ) + t * I)‖ ≤ CH * (1 + |t|) * (1 + Real.log (2 + |t|)) := by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · refine ⟨?_, ?_, fun x hx => (hc_prop x hx).2⟩
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [Finset.mem_singleton] at ht'; subst ht'
        refine ⟨?_, ?_, fun x hx => (hd_prop x hx).2⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
    have hint_bd : |∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + t * I)).im| ≤
        (5 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2)) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -(3 / 4 : ℝ)) (b := (7 / 4))
        (C := CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2))
        (fun x hx => ?_)).trans_eq ?_
      · rw [Set.uIoc_of_le (by norm_num)] at hx
        have hx' := Set.Ioc_subset_Icc_self hx
        rw [Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans ?_
        have hunf : F ((x : ℂ) + t * I) = logDeriv Λfn ((x : ℂ) + t * I) * hTest ((x : ℂ) + t * I) := rfl
        rw [hunf, norm_mul]
        have hLD : ‖logDeriv Λfn ((x : ℂ) + t * I)‖ ≤
            CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) := by
          refine (ht_bd.2.2 x hx').trans ?_
          have h1t : 0 ≤ 1 + |t| := by positivity
          have hlog : 0 ≤ 1 + Real.log (2 + |t|) := by
            have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 2 + |t|)
            linarith
          gcongr
          · exact ht_bd.2.1
          · exact ht_bd.2.1
        have hh : ‖hTest ((x : ℂ) + t * I)‖ ≤ 15 / (n : ℝ) ^ 2 := by
          have hh1 := norm_hTest_le ((x : ℂ) + t * I) (.inl (by
            simp; linarith [ht_bd.1, show (10 : ℝ) ≤ n by exact_mod_cast hn10]))
          have hns : (n : ℝ) ^ 2 ≤ ‖(x : ℂ) + t * I‖ ^ 2 + 1 := by
            have him : |t| ≤ ‖(x : ℂ) + t * I‖ := by
              have := Complex.abs_im_le_norm ((x : ℂ) + t * I); simpa using this
            have := pow_le_pow_left₀ hn_pos.le (ht_bd.1.trans him) 2
            linarith
          exact hh1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hns)
        have hlog' := Real.log_nonneg (by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10] :
          (1 : ℝ) ≤ 2 + ((n : ℝ) + 1))
        exact mul_le_mul hLD hh (norm_nonneg _) (by positivity)
      · rw [show |(7 / 4 : ℝ) - -(3 / 4 : ℝ)| = 5 / 2 by norm_num]
        ring
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    have hpos_r : 0 ≤ CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2) := by
      have := Real.log_nonneg (by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10] :
        (1 : ℝ) ≤ 2 + ((n : ℝ) + 1))
      positivity
    calc |∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + t * I)).im|
        ≤ (5 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2)) :=
          hint_bd
      _ ≤ (3 : ℝ) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2)) := by
          gcongr; norm_num
      _ ≤ (15 : ℝ) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (15 / (n : ℝ) ^ 2)) := by
          linarith [hpos_r]
      _ = (1 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) * 6 := by
          ring
      _ ≤ (1 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) * (2 * Real.pi) := by
          have hlog_nn := Real.log_nonneg (by linarith [show (10 : ℝ) ≤ n by exact_mod_cast hn10] :
            (1 : ℝ) ≤ 2 + ((n : ℝ) + 1))
          have hpos_r2 : 0 ≤ (1 / 2) * (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) := by
            positivity
          exact mul_le_mul_of_nonneg_left h2pi hpos_r2
  -- Left vertical edge via FE + conj symmetry
  have hleft_eq := left_vertical_edge_re_eq hχ hχ1 c d hcd_le
  -- Bound `(log q) * ∫ (hTest(7/4 + y*I)).re / (2π) ≤ log q`
  have hlogq_term := logq_vertical_term_le q (by omega) c d hcd_le
  have hright_shift := right_shift_bound hχ1 hCR1 hCR2 hright n hn10 c d hnc_le hc_le hd_ge hd_le
  -- Assemble all 4 parts of `rectInt`
  have hrect_split : (TernaryGoldbach.Explicit.rectInt F z0 w0).im / (2 * Real.pi) =
      ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
       (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im)) / (2 * Real.pi) +
      (Real.log q * (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re)) / (2 * Real.pi) +
      2 * ((∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) / (2 * Real.pi)) := by
    rw [hrect_im]
    have hl : (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) - (∫ y in c..d, (F (-(3 / 4 : ℂ) + y * I)).re) =
        Real.log q * (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re) +
          2 * (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) := by linarith [hleft_eq]
    have hsum_num : ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
        (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im) +
        (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) -
        (∫ y in c..d, (F (-(3 / 4 : ℂ) + y * I)).re)) =
        ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
        (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im)) +
        (Real.log q * (∫ y in c..d, (hTest ((7 / 4 : ℂ) + y * I)).re)) +
        2 * (∫ y in c..d, (F ((7 / 4 : ℂ) + y * I)).re) := by linarith [hl]
    rw [hsum_num]; ring
  have hc_bd := hhoriz_bd c (Finset.mem_insert_self _ _)
  have hd_bd := hhoriz_bd d (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hhor_abs : ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
       (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im)) / (2 * Real.pi) ≤
      CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2) := by
    have a1 := le_abs_self ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
        (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im))
    have a2 := abs_sub_le (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) 0
        (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im)
    simp only [sub_zero, zero_sub, abs_neg] at a2
    have hdiv : ((∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im) -
         (∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im)) / (2 * Real.pi) ≤
        |∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + c * I)).im| / (2 * Real.pi) +
        |∫ x in (-(3 / 4 : ℝ))..(7 / 4), (F ((x : ℂ) + d * I)).im| / (2 * Real.pi) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (a1.trans a2) (by positivity)
    linarith
  linarith

private lemma sum_k2_le_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (Z0 : Finset ℂ) (hZ0 : ∀ s ∈ Z0, 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0) :
    (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * k2 ρ.im) ≤ (1 / 2) * Real.log q + 0.24 := by
  classical
  have hχ1 : χ ≠ 1 := DirichletBasics.ne_one_of_isPrimitive_of_two_le hq hχ
  have hχ1' : χ⁻¹ ≠ 1 := fun h => hχ1 (by simpa using congrArg Inv.inv h)
  let Λfn := DirichletCharacter.completedLFunction χ
  let Λfn' := DirichletCharacter.completedLFunction χ⁻¹
  have hΛ_diff : Differentiable ℂ Λfn := DirichletCharacter.differentiable_completedLFunction hχ1
  have hΛ_ana : AnalyticOnNhd ℂ Λfn Set.univ := fun z _ => hΛ_diff.analyticAt z
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  obtain ⟨CH, hCH, hhoriz⟩ := exists_good_horizontal_edges_completed hχ hχ1
  obtain ⟨CR1, CR2, hCR1, hCR2, hright⟩ := norm_logDeriv_completed_right_le χ hχ1
  -- Choose radius `R0` larger than every `|ρ.im|` for `ρ ∈ Z0`
  let R0 : ℝ := (∑ ρ ∈ Z0, |ρ.im|) + 10
  have hR0_ge : ∀ ρ ∈ Z0, |ρ.im| + 10 ≤ R0 := fun ρ hρ => by
    have := Finset.single_le_sum (fun (u : ℂ) _ => abs_nonneg u.im) hρ
    linarith
  -- For each `n : ℕ` with `R0 ≤ n`, pick `c_n ∈ [-n-1, -n]` and `d_n ∈ [n, n+1]`
  have hpick : ∀ n : ℕ, 5 ≤ n →
      ∃ c ∈ Icc (-(n : ℝ) - 1) (-(n : ℝ)), ∃ d ∈ Icc (n : ℝ) ((n : ℝ) + 1),
        (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4), Λfn ((x : ℂ) + c * I) ≠ 0 ∧
          ‖logDeriv Λfn ((x : ℂ) + c * I)‖ ≤ CH * (1 + |c|) * (1 + Real.log (2 + |c|))) ∧
        (∀ x ∈ Icc (-(3 / 4 : ℝ)) (7 / 4), Λfn ((x : ℂ) + d * I) ≠ 0 ∧
          ‖logDeriv Λfn ((x : ℂ) + d * I)‖ ≤ CH * (1 + |d|) * (1 + Real.log (2 + |d|))) := by
    intro n hn
    obtain ⟨c, hc, hc_nz, hc_bd⟩ := hhoriz (-(n : ℝ) - 1) (by
      rw [abs_of_nonpos (by linarith [show (5 : ℝ) ≤ n by exact_mod_cast hn])]
      linarith [show (5 : ℝ) ≤ n by exact_mod_cast hn])
    obtain ⟨d, hd, hd_nz, hd_bd⟩ := hhoriz (n : ℝ) (by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : 4 ≤ n))
    refine ⟨c, by simpa [sub_eq_add_neg, add_assoc] using hc, d, hd,
      fun x hx => ⟨hc_nz x hx, hc_bd x hx⟩, fun x hx => ⟨hd_nz x hx, hd_bd x hx⟩⟩
  have hstep : ∀ n : ℕ, R0 ≤ n → 10 ≤ n →
      (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (2 * k2 ρ.im)) ≤
        Real.log q + 2 * (logDeriv Λfn 2).re +
          (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) +
          2 * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
            CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) :=
    fun n hnR hn10 => sum_k2_step hGRH hq hχ hχ1 Z0 hZ0 hCH hhoriz hCR1 hCR2 hright R0 hR0_ge hpick n hnR hn10
  -- Take limit `n → ∞`
  let E : ℕ → ℝ := fun n =>
    (CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) +
      2 * ((Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ)) +
        CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2))
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    have hlog_o : ∀ A B : ℝ, 1 ≤ A → 0 ≤ B →
        Tendsto (fun n : ℕ => Real.log (A + B * ((n : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
      intro A B hA hB
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2⁻¹)).comp tendsto_natCast_atTop_atTop
          |>.const_mul (2 * (A + B + 1)))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hu1 : (1 : ℝ) ≤ A + B * ((n : ℝ) + 1) := by nlinarith
      have hsqrt : Real.log (A + B * ((n : ℝ) + 1)) ≤ 2 * Real.sqrt (A + B * ((n : ℝ) + 1)) := by
        have hs1 : 1 ≤ Real.sqrt (A + B * ((n : ℝ) + 1)) := Real.one_le_sqrt.mpr hu1
        have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hs1)
        have hsq : Real.sqrt (A + B * ((n : ℝ) + 1)) ^ 2 = A + B * ((n : ℝ) + 1) := Real.sq_sqrt (by positivity)
        have h2 : Real.log (A + B * ((n : ℝ) + 1)) = 2 * Real.log (Real.sqrt (A + B * ((n : ℝ) + 1))) := by
          calc Real.log (A + B * ((n : ℝ) + 1))
              = Real.log (Real.sqrt (A + B * ((n : ℝ) + 1)) ^ 2) := by rw [hsq]
            _ = 2 * Real.log (Real.sqrt (A + B * ((n : ℝ) + 1))) := by rw [Real.log_pow]; norm_num
        rw [h2]; linarith
      have hlin : Real.sqrt (A + B * ((n : ℝ) + 1)) ≤ (A + B + 1) * Real.sqrt n := by
        have hm : A + B * ((n : ℝ) + 1) ≤ (A + B + 1) ^ 2 * n := by
          have hA1 : A ≤ A * n := le_mul_of_one_le_right (by linarith) hn1
          have hBn : B * ((n : ℝ) + 1) ≤ (2 * B + 1) * n := by nlinarith
          have hsq : A + (2 * B + 1) ≤ (A + B + 1) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℝ) ≤ n)]
        calc Real.sqrt (A + B * ((n : ℝ) + 1))
            ≤ Real.sqrt ((A + B + 1) ^ 2 * n) := Real.sqrt_le_sqrt hm
          _ = (A + B + 1) * Real.sqrt n := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hu1) (by linarith))]
      have hnrpow : Real.sqrt n / (n : ℝ) = (n : ℝ) ^ (-2⁻¹ : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hn_pos : (0 : ℝ) < n := by linarith
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        norm_num
      rw [div_le_iff₀ (by linarith)]
      calc Real.log (A + B * ((n : ℝ) + 1))
          ≤ 2 * ((A + B + 1) * Real.sqrt n) := hsqrt.trans (by linarith)
        _ = 2 * (A + B + 1) * (n : ℝ) ^ (-2⁻¹ : ℝ) * (n : ℝ) := by
            rw [← hnrpow]; field_simp
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℤ)) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
      simpa [zpow_neg, zpow_two] using hp
    have ht1 : Tendsto (fun n : ℕ => CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2))
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ => CH * (1 + ((n : ℝ) + 1)) * (1 + Real.log (2 + ((n : ℝ) + 1))) * (75 / (n : ℝ) ^ 2)) =ᶠ[atTop]
          (fun n : ℕ => (75 * CH) * ((2 / (n : ℝ) + 1) * (1 / (n : ℝ) + Real.log (2 + 1 * ((n : ℝ) + 1)) / (n : ℝ)))) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp; ring
      rw [tendsto_congr' heq]
      have hlim : Tendsto (fun n : ℕ => (75 * CH) * ((2 / (n : ℝ) + 1) * (1 / (n : ℝ) + Real.log (2 + 1 * ((n : ℝ) + 1)) / (n : ℝ))))
          atTop (𝓝 ((75 * CH) * ((2 * 0 + 1) * (0 + 0)))) := by
        refine Tendsto.const_mul _ (Tendsto.mul ?_ ?_)
        · simpa only [div_eq_mul_inv] using (hinv.const_mul 2).add tendsto_const_nhds
        · simpa only [one_div] using hinv.add (hlog_o 2 1 (by norm_num) (by norm_num))
      simpa using hlim
    have ht2 : Tendsto (fun n : ℕ => (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ))) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => (Real.log (2 + 4 * ((n : ℝ) + 1)) + CR1) * (150 / (n : ℝ))) =ᶠ[atTop]
          (fun n : ℕ => 150 * (Real.log (2 + 4 * ((n : ℝ) + 1)) / (n : ℝ) + CR1 * (n : ℝ)⁻¹)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp
      rw [tendsto_congr' heq]
      have hlim : Tendsto (fun n : ℕ => 150 * (Real.log (2 + 4 * ((n : ℝ) + 1)) / (n : ℝ) + CR1 * (n : ℝ)⁻¹))
          atTop (𝓝 (150 * (0 + CR1 * 0))) :=
        Tendsto.const_mul _ ((hlog_o 2 4 (by norm_num) (by norm_num)).add (hinv.const_mul CR1))
      simpa using hlim
    have ht3 : Tendsto (fun n : ℕ => CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => CR2 * (1 + 2 * ((n : ℝ) + 1)) * (30 / (n : ℝ) ^ 2)) =ᶠ[atTop]
          (fun n : ℕ => (30 * CR2) * (3 * (n : ℝ) ^ (-2 : ℤ) + 2 * (n : ℝ)⁻¹)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [zpow_neg, zpow_two]; field_simp; ring
      rw [tendsto_congr' heq]
      have hlim : Tendsto (fun n : ℕ => (30 * CR2) * (3 * (n : ℝ) ^ (-2 : ℤ) + 2 * (n : ℝ)⁻¹))
          atTop (𝓝 ((30 * CR2) * (3 * 0 + 2 * 0))) :=
        Tendsto.const_mul _ ((hinv2.const_mul 3).add (hinv.const_mul 2))
      simpa using hlim
    have h0 : (0 : ℝ) + 2 * (0 + 0) = 0 := by norm_num
    simpa only [E, h0] using ht1.add ((ht2.add ht3).const_mul 2)
  have hfinal : (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (2 * k2 ρ.im)) ≤
      Real.log q + 2 * (logDeriv Λfn 2).re := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using tendsto_const_nhds.add hE_lim) ?_
    filter_upwards [eventually_ge_atTop (max (Nat.ceil R0) 10)] with n hn
    have h1 : R0 ≤ n := (Nat.le_ceil R0).trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have h2 : 10 ≤ n := le_trans (le_max_right _ _) hn
    simpa only [E, add_assoc] using hstep n h1 h2
  have hre2 := re_logDeriv_completedLFunction_two_le χ hχ1
  have hmul2 : (∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (2 * k2 ρ.im)) =
      2 * ∑ ρ ∈ Z0, (analyticOrderNatAt χ.LFunction ρ : ℝ) * k2 ρ.im := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-! ## Part 3: Abel summation zero sum bound -/

private lemma inv_sqrt_quarter_le_three_k2_add (t : ℝ) :
    1 / Real.sqrt (1 / 4 + t ^ 2) ≤ 3 * k2 t + 3 / 50 := by
  have hrad : 0 < 1 / 4 + t ^ 2 := by positivity
  have hspos : 0 < Real.sqrt (1 / 4 + t ^ 2) := Real.sqrt_pos.mpr hrad
  have hk_nn : 0 ≤ k2 t := by unfold k2; positivity
  have hkpos : 0 < 3 * k2 t + 3 / 50 := by linarith
  rw [div_le_iff₀ hspos]
  have hden : 0 < 9 / 4 + t ^ 2 := by positivity
  have hrew : 3 * k2 t + 3 / 50 = (4.635 + 0.06 * t ^ 2) / (9 / 4 + t ^ 2) := by
    unfold k2; field_simp; ring
  have hpoly : (9 / 4 + t ^ 2) ^ 2 ≤ (1 / 4 + t ^ 2) * (4.635 + 0.06 * t ^ 2) ^ 2 := by
    have hnonneg : 0 ≤ t ^ 2 * (0.06 * t ^ 2 - 3.691) ^ 2 := by positivity
    nlinarith [sq_nonneg (t ^ 2)]
  have hsq : 1 ≤ (3 * k2 t + 3 / 50) ^ 2 * (1 / 4 + t ^ 2) := by
    rw [hrew, div_pow, div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hden)]
    linarith [hpoly]
  have hsq2 : (1 : ℝ) ^ 2 ≤ ((3 * k2 t + 3 / 50) * Real.sqrt (1 / 4 + t ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad.le]; linarith
  nlinarith [mul_nonneg hkpos.le hspos.le]

private lemma sum_finset_intervalIntegral {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp
    · simp
  | @insert x s hx ih =>
    have hf_x : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hf_s : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hi_s, heq_s⟩ := ih hf_s
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert hx]
      exact hf_x.add hi_s
    · simp_rw [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add hf_x hi_s, heq_s]

private lemma indicator_intervalIntegrable_and_eq {a b r : ℝ} (har : a ≤ r) (hrb : r ≤ b)
    (ψ' : ℝ → ℝ) (hcont : ContinuousOn ψ' (Icc a b)) :
    IntervalIntegrable (fun t => if r ≤ t then ψ' t else 0) volume a b ∧
      (∫ t in a..b, if r ≤ t then ψ' t else 0) = ∫ t in r..b, ψ' t := by
  have hae1 : ∀ᵐ t ∂(volume.restrict (Ι a r)), (0 : ℝ) = (if r ≤ t then ψ' t else 0) := by
    rw [Set.uIoc_of_le har, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t ∂volume, t ≠ r := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht hmem
    have hlt : t < r := lt_of_le_of_ne hmem.2 ht
    simp [not_le.mpr hlt]
  have hae2 : ∀ᵐ t ∂(volume.restrict (Ι r b)), ψ' t = (if r ≤ t then ψ' t else 0) := by
    rw [Set.uIoc_of_le hrb, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact MeasureTheory.ae_of_all _ fun t ht => (if_pos ht.1.le).symm
  have i1 : IntervalIntegrable (fun t => if r ≤ t then ψ' t else 0) volume a r :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae1
  have i2 : IntervalIntegrable (fun t => if r ≤ t then ψ' t else 0) volume r b :=
    ((hcont.mono (Icc_subset_Icc har le_rfl)).intervalIntegrable_of_Icc hrb).congr_ae hae2
  have hae1' : ∀ᵐ t ∂volume, t ∈ Ι a r → (if r ≤ t then ψ' t else 0) = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ r := MeasureTheory.ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht hmem
    rw [Set.uIoc_of_le har] at hmem
    exact ite_eq_right_iff.mpr fun hle => absurd hle (not_le.mpr (lt_of_le_of_ne hmem.2 ht))
  have hae2' : ∀ᵐ t ∂volume, t ∈ Ι r b → (if r ≤ t then ψ' t else 0) = ψ' t := by
    filter_upwards with t hmem
    rw [Set.uIoc_of_le hrb] at hmem
    exact if_pos hmem.1.le
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_ae hae1',
    intervalIntegral.integral_congr_ae hae2']
  simp

private lemma abel_sum_filter (Z : Finset ℂ) (w : ℂ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (ψ ψ' : ℝ → ℝ)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (hcont : ContinuousOn ψ' (Icc a b)) :
    IntervalIntegrable (fun t => (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), w ρ) * (-ψ' t)) volume a b ∧
      (∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b), w ρ * ψ |ρ.im|) =
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ b), w ρ) * ψ b -
        (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ a), w ρ) * ψ a +
        ∫ t in a..b, (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), w ρ) * (-ψ' t) := by
  classical
  let Z_ab := Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ b)
  let N : ℝ → ℝ := fun t => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), w ρ
  have hψ_cont : ContinuousOn ψ' (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  have hint_ψ' : IntervalIntegrable ψ' volume a b := hcont.intervalIntegrable_of_Icc hab
  have hint_each : ∀ ρ ∈ Z,
      IntervalIntegrable (fun t => if |ρ.im| ≤ t then w ρ * (-ψ' t) else 0) volume a b := by
    intro ρ _
    rcases le_or_gt |ρ.im| a with ha | ha
    · have hae : ∀ᵐ t ∂(volume.restrict (Ι a b)),
          w ρ * (-ψ' t) = (if |ρ.im| ≤ t then w ρ * (-ψ' t) else 0) := by
        rw [Set.uIoc_of_le hab, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        exact MeasureTheory.ae_of_all _ fun t ht => (if_pos (ha.trans ht.1.le)).symm
      exact (hint_ψ'.neg.const_mul (w ρ)).congr_ae hae
    · rcases le_or_gt |ρ.im| b with hb | hb
      · have hneg := (indicator_intervalIntegrable_and_eq ha.le hb (fun t => -ψ' t) hcont.neg).1
        simpa [apply_ite (fun x => w ρ * x), mul_zero] using hneg.const_mul (w ρ)
      · have hae : ∀ᵐ t ∂(volume.restrict (Ι a b)),
            (0 : ℝ) = (if |ρ.im| ≤ t then w ρ * (-ψ' t) else 0) := by
          rw [Set.uIoc_of_le hab, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
          exact MeasureTheory.ae_of_all _ fun t ht =>
            (if_neg (not_le.mpr (ht.2.trans_lt hb))).symm
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae
  have hN_int : IntervalIntegrable (fun t => N t * (-ψ' t)) volume a b := by
    have hfun : (fun t => N t * (-ψ' t)) =
        fun t => ∑ ρ ∈ Z, (if |ρ.im| ≤ t then w ρ * (-ψ' t) else 0) := by
      ext t
      simp only [N, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
    rw [hfun]
    exact (sum_finset_intervalIntegral Z _ a b hint_each).1
  have hterm_ind : ∀ ρ ∈ Z_ab,
      IntervalIntegrable (fun t => w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) volume a b ∧
      w ρ * ψ |ρ.im| = w ρ * ψ b - ∫ t in a..b, w ρ * (if |ρ.im| ≤ t then ψ' t else 0) := by
    intro ρ hρ
    have hmem := (Finset.mem_filter.mp hρ).2
    have h1 := indicator_intervalIntegrable_and_eq hmem.1.le hmem.2 ψ' hcont
    have hderiv' : ∀ t ∈ Set.uIcc |ρ.im| b, HasDerivAt ψ (ψ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hmem.2] at ht
      exact hderiv t ⟨hmem.1.le.trans ht.1, ht.2⟩
    have hint_rb : IntervalIntegrable ψ' volume |ρ.im| b :=
      (hcont.mono (Icc_subset_Icc hmem.1.le le_rfl)).intervalIntegrable_of_Icc hmem.2
    have hftc : ∫ t in |ρ.im|..b, ψ' t = ψ b - ψ |ρ.im| :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint_rb
    refine ⟨h1.1.const_mul (w ρ), ?_⟩
    rw [intervalIntegral.integral_const_mul, h1.2, hftc]
    ring
  have hsum_step := sum_finset_intervalIntegral Z_ab
    (fun ρ t => w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) a b (fun ρ hρ => (hterm_ind ρ hρ).1)
  have hsum_id : (∑ ρ ∈ Z_ab, w ρ * ψ |ρ.im|) =
      (∑ ρ ∈ Z_ab, w ρ) * ψ b -
      ∫ t in a..b, ∑ ρ ∈ Z_ab, w ρ * (if |ρ.im| ≤ t then ψ' t else 0) := by
    have h1 : (∑ ρ ∈ Z_ab, w ρ * ψ |ρ.im|) =
        ∑ ρ ∈ Z_ab, (w ρ * ψ b - ∫ t in a..b, w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) :=
      Finset.sum_congr rfl fun ρ hρ => (hterm_ind ρ hρ).2
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_step.2]
  have hZ_split : (∑ ρ ∈ Z_ab, w ρ) = N b - N a := by
    have hsub : Z.filter (fun ρ => |ρ.im| ≤ a) ⊆ Z.filter (fun ρ => |ρ.im| ≤ b) :=
      fun ρ hρ => by
        rw [Finset.mem_filter] at hρ ⊢
        exact ⟨hρ.1, hρ.2.trans hab⟩
    have hdisj : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ a)) Z_ab := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith [h1.2, h2.2.1]
    have hunion : Z.filter (fun ρ => |ρ.im| ≤ a) ∪ Z_ab = Z.filter (fun ρ => |ρ.im| ≤ b) := by
      ext ρ
      simp only [Z_ab, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hZ, hle⟩ | ⟨hZ, _, hle⟩)
        · exact ⟨hZ, hle.trans hab⟩
        · exact ⟨hZ, hle⟩
      · rintro ⟨hZ, hle⟩
        rcases le_or_gt |ρ.im| a with ha | ha
        · exact Or.inl ⟨hZ, ha⟩
        · exact Or.inr ⟨hZ, ha, hle⟩
    have := Finset.sum_union hdisj (f := w)
    rw [hunion] at this
    dsimp only [N]
    linarith
  have hae_integrand : ∀ᵐ t ∂(volume.restrict (Ι a b)),
      (∑ ρ ∈ Z_ab, w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) = (N t - N a) * ψ' t := by
    rw [Set.uIoc_of_le hab, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine MeasureTheory.ae_of_all _ fun t ht => ?_
    have hsub_t : Z.filter (fun ρ => |ρ.im| ≤ a) ⊆ Z.filter (fun ρ => |ρ.im| ≤ t) :=
      fun ρ hρ => by
        rw [Finset.mem_filter] at hρ ⊢
        exact ⟨hρ.1, hρ.2.trans ht.1.le⟩
    have hdisj_t : Disjoint (Z.filter (fun ρ => |ρ.im| ≤ a))
        (Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ t)) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith [h1.2, h2.2.1]
    have hunion_t : Z.filter (fun ρ => |ρ.im| ≤ a) ∪ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ t) =
        Z.filter (fun ρ => |ρ.im| ≤ t) := by
      ext ρ
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hZ, hle⟩ | ⟨hZ, _, hle⟩)
        · exact ⟨hZ, hle.trans ht.1.le⟩
        · exact ⟨hZ, hle⟩
      · rintro ⟨hZ, hle⟩
        rcases le_or_gt |ρ.im| a with ha | ha
        · exact Or.inl ⟨hZ, ha⟩
        · exact Or.inr ⟨hZ, ha, hle⟩
    have hNt_eq : (∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ t), w ρ) = N t - N a := by
      have := Finset.sum_union hdisj_t (f := w)
      rw [hunion_t] at this
      dsimp only [N]
      linarith
    have hZ_ab_t : (∑ ρ ∈ Z_ab, w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) =
        (∑ ρ ∈ Z.filter (fun ρ => a < |ρ.im| ∧ |ρ.im| ≤ t), w ρ) * ψ' t := by
      rw [Finset.sum_filter, Finset.sum_mul]
      simp only [Z_ab, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases ha : a < |ρ.im|
      · by_cases htb : |ρ.im| ≤ b
        · by_cases hlt : |ρ.im| ≤ t
          · simp [ha, htb, hlt]
          · simp [ha, htb, hlt]
        · have hnt : ¬ |ρ.im| ≤ t := fun h => htb (h.trans ht.2)
          simp [ha, htb, hnt]
      · simp [ha]
    rw [hZ_ab_t, hNt_eq]
  have hint_Na : IntervalIntegrable (fun t => N a * ψ' t) volume a b :=
    hint_ψ'.const_mul (N a)
  have hint_Npos : IntervalIntegrable (fun t => N t * ψ' t) volume a b :=
    hN_int.neg.congr_ae (MeasureTheory.ae_of_all _ fun t => by simp)
  have hint_diff : IntervalIntegrable (fun t => (N t - N a) * ψ' t) volume a b := by
    have hsub : (fun t => (N t - N a) * ψ' t) = fun t => N t * ψ' t - N a * ψ' t := by
      ext t; ring
    rw [hsub]
    exact hint_Npos.sub hint_Na
  have hint_diff_eq : (∫ t in a..b, (N t - N a) * ψ' t) =
      (∫ t in a..b, N t * ψ' t) - N a * (ψ b - ψ a) := by
    have hsub : (fun t => (N t - N a) * ψ' t) = fun t => N t * ψ' t - N a * ψ' t := by
      ext t; ring
    rw [hsub, intervalIntegral.integral_sub hint_Npos hint_Na, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht; exact hderiv t ht) hint_ψ']
  have hneg_int : (∫ t in a..b, N t * (-ψ' t)) = -(∫ t in a..b, N t * ψ' t) := by
    have h1 : (fun t => N t * (-ψ' t)) = fun t => -(N t * ψ' t) := by ext t; ring
    rw [h1, intervalIntegral.integral_neg]
  have hae_int' : ∀ᵐ t ∂volume,
      t ∈ Ι a b → (∑ ρ ∈ Z_ab, w ρ * (if |ρ.im| ≤ t then ψ' t else 0)) = (N t - N a) * ψ' t := by
    rwa [← MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine ⟨hN_int, ?_⟩
  rw [hsum_id, hZ_split, intervalIntegral.integral_congr_ae hae_int', hint_diff_eq, hneg_int]
  ring

private noncomputable def dirCountMain (q : ℕ) (t : ℝ) : ℝ :=
  (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) +
    0.35 * Real.log ((q : ℝ) * t) + 6.5

private lemma continuousOn_dirCountMain {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (dirCountMain q) (Icc a b) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold dirCountMain
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) continuousOn_const
  · refine ContinuousOn.mul (continuousOn_id.div_const _) ?_
    refine ContinuousOn.log ?_ fun t ht => ?_
    · exact ((continuousOn_const.mul continuousOn_id).div_const _)
    · have ht0 : 0 < t := ha.trans_le ht.1
      positivity
  · refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.log (continuousOn_const.mul continuousOn_id) fun t ht => ?_
    have ht0 : 0 < t := ha.trans_le ht.1
    positivity

private lemma integral_dirCountMain_div_sq {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => dirCountMain q t / t ^ 2) volume a b ∧
      (∫ t in a..b, dirCountMain q t / t ^ 2) =
        (Real.log ((q : ℝ) * b / (2 * Real.pi * Real.exp 1)) ^ 2 -
          Real.log ((q : ℝ) * a / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) +
          0.35 * ((Real.log ((q : ℝ) * a) + 1) / a - (Real.log ((q : ℝ) * b) + 1) / b) +
          6.5 * (1 / a - 1 / b) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let c : ℝ := (q : ℝ) / (2 * Real.pi * Real.exp 1)
  have hc0 : 0 < c := by positivity
  let F : ℝ → ℝ := fun t =>
    Real.log (c * t) ^ 2 / (2 * Real.pi) - 0.35 * (Real.log ((q : ℝ) * t) + 1) / t - 6.5 / t
  have hcont : ContinuousOn (fun t => dirCountMain q t / t ^ 2) (Icc a b) := by
    refine (continuousOn_dirCountMain hq ha).div (continuous_pow 2).continuousOn fun t ht => ?_
    exact pow_ne_zero 2 (ha.trans_le ht.1).ne'
  have hint : IntervalIntegrable (fun t => dirCountMain q t / t ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (dirCountMain q t / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hct : c * t ≠ 0 := (mul_pos hc0 ht0).ne'
    have hqt : (q : ℝ) * t ≠ 0 := (mul_pos hq0 ht0).ne'
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (c * s)) (t⁻¹) t := by
      have h := ((hasDerivAt_id t).const_mul c).log hct
      refine h.congr_deriv ?_
      simp only [id_eq, mul_one]; field_simp
    have hd1sq : HasDerivAt (fun s : ℝ => Real.log (c * s) ^ 2 / (2 * Real.pi))
        ((2 * Real.log (c * t) * t⁻¹) / (2 * Real.pi)) t := by
      simpa using (hd1.pow 2).div_const (2 * Real.pi)
    have hd2 : HasDerivAt (fun s : ℝ => 0.35 * (Real.log ((q : ℝ) * s) + 1)) (0.35 * t⁻¹) t := by
      have h := ((hasDerivAt_id t).const_mul (q : ℝ)).log hqt
      have h' : HasDerivAt (fun s : ℝ => Real.log ((q : ℝ) * s) + 1) (t⁻¹) t := by
        simpa using (h.add_const 1).congr_deriv (by simp only [id_eq, mul_one]; field_simp)
      exact h'.const_mul 0.35
    have hd2div : HasDerivAt (fun s : ℝ => 0.35 * (Real.log ((q : ℝ) * s) + 1) / s)
        ((0.35 * t⁻¹ * t - 0.35 * (Real.log ((q : ℝ) * t) + 1) * 1) / t ^ 2) t :=
      hd2.div (hasDerivAt_id t) ht0.ne'
    have hd3 : HasDerivAt (fun s : ℝ => 6.5 / s) ((0 * t - 6.5 * 1) / t ^ 2) t :=
      (hasDerivAt_const t (6.5 : ℝ)).div (hasDerivAt_id t) ht0.ne'
    refine ((hd1sq.sub hd2div).sub hd3).congr_deriv ?_
    unfold dirCountMain
    have hct_eq : (q : ℝ) * t / (2 * Real.pi * Real.exp 1) = c * t := by dsimp [c]; ring
    rw [hct_eq]
    field_simp [ht0.ne']
    ring
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, c]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := (ha.trans_le hab).ne'
  have heq_a : (q : ℝ) * a / (2 * Real.pi * Real.exp 1) =
      (q : ℝ) / (2 * Real.pi * Real.exp 1) * a := by ring
  have heq_b : (q : ℝ) * b / (2 * Real.pi * Real.exp 1) =
      (q : ℝ) / (2 * Real.pi * Real.exp 1) * b := by ring
  rw [heq_a, heq_b]
  ring

private lemma integral_dirCountMain_mul_three_div_fourth {q : ℕ} (hq : 1 ≤ q) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => dirCountMain q t * (3 / t ^ 4)) volume a b ∧
      (∫ t in a..b, dirCountMain q t * (3 / t ^ 4)) =
        (3 / (2 * Real.pi)) *
            ((Real.log ((q : ℝ) * a / (2 * Real.pi * Real.exp 1)) + 1 / 2) / a ^ 2 -
              (Real.log ((q : ℝ) * b / (2 * Real.pi * Real.exp 1)) + 1 / 2) / b ^ 2) +
          0.35 * ((Real.log ((q : ℝ) * a) + 1 / 3) / a ^ 3 -
            (Real.log ((q : ℝ) * b) + 1 / 3) / b ^ 3) +
          6.5 * (1 / a ^ 3 - 1 / b ^ 3) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  let c : ℝ := (q : ℝ) / (2 * Real.pi * Real.exp 1)
  have hc0 : 0 < c := by positivity
  let F : ℝ → ℝ := fun t =>
    -(3 / (2 * Real.pi)) * ((Real.log (c * t) + 1 / 2) / t ^ 2) -
      0.35 * ((Real.log ((q : ℝ) * t) + 1 / 3) / t ^ 3) - 6.5 / t ^ 3
  have hcont : ContinuousOn (fun t => dirCountMain q t * (3 / t ^ 4)) (Icc a b) := by
    refine (continuousOn_dirCountMain hq ha).mul
      (continuousOn_const.div (continuous_pow 4).continuousOn fun t ht => ?_)
    exact pow_ne_zero 4 (ha.trans_le ht.1).ne'
  have hint : IntervalIntegrable (fun t => dirCountMain q t * (3 / t ^ 4)) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (dirCountMain q t * (3 / t ^ 4)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hct : c * t ≠ 0 := (mul_pos hc0 ht0).ne'
    have hqt : (q : ℝ) * t ≠ 0 := (mul_pos hq0 ht0).ne'
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht0.ne'
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (c * s) + 1 / 2) (t⁻¹) t := by
      have h := (((hasDerivAt_id t).const_mul c).log hct).add_const (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [id_eq, mul_one]; field_simp
    have hd1d : HasDerivAt (fun s : ℝ => (Real.log (c * s) + 1 / 2) / s ^ 2)
        ((t⁻¹ * t ^ 2 - (Real.log (c * t) + 1 / 2) * (2 * t)) / (t ^ 2) ^ 2) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hd1.div hpow ht2
    have hd2 : HasDerivAt (fun s : ℝ => Real.log ((q : ℝ) * s) + 1 / 3) (t⁻¹) t := by
      have h := (((hasDerivAt_id t).const_mul (q : ℝ)).log hqt).add_const (1 / 3 : ℝ)
      refine h.congr_deriv ?_
      simp only [id_eq, mul_one]; field_simp
    have hd2d : HasDerivAt (fun s : ℝ => (Real.log ((q : ℝ) * s) + 1 / 3) / s ^ 3)
        ((t⁻¹ * t ^ 3 - (Real.log ((q : ℝ) * t) + 1 / 3) * (3 * t ^ 2)) / (t ^ 3) ^ 2) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact hd2.div hpow ht3
    have hd3 : HasDerivAt (fun s : ℝ => 6.5 / s ^ 3)
        ((0 * t ^ 3 - 6.5 * (3 * t ^ 2)) / (t ^ 3) ^ 2) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact (hasDerivAt_const t (6.5 : ℝ)).div hpow ht3
    refine (((hd1d.const_mul (-(3 / (2 * Real.pi)))).sub (hd2d.const_mul 0.35)).sub hd3).congr_deriv ?_
    unfold dirCountMain
    have hct_eq : (q : ℝ) * t / (2 * Real.pi * Real.exp 1) = c * t := by dsimp [c]; ring
    rw [hct_eq]
    field_simp [ht0.ne']
    ring
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, c]
  have heq_a : (q : ℝ) * a / (2 * Real.pi * Real.exp 1) =
      (q : ℝ) / (2 * Real.pi * Real.exp 1) * a := by ring
  have heq_b : (q : ℝ) * b / (2 * Real.pi * Real.exp 1) =
      (q : ℝ) / (2 * Real.pi * Real.exp 1) * b := by ring
  rw [heq_a, heq_b]
  ring

private lemma zero_sum_coeff_bounds :
    (3 / (4 * Real.pi) - Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) + 0.35 / 20000 ≤ -0.212) ∧
    (3 / 2 + 27 / (25 * Real.pi) + 0.021 + 0.35 / 18 + 3 / (2 * Real.pi) + 0.35 / 10000 -
        Real.log 18 / Real.pi - 1 / Real.pi + 0.35 / 18 ≤ 1.181) ∧
    (0.72 + 0.39 + (27 / (25 * Real.pi)) * (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) +
        0.021 * Real.log 18 + Real.log 18 * Real.log (2 * Real.pi * Real.exp 1) / Real.pi -
        Real.log 18 ^ 2 / (2 * Real.pi) + (0.35 * (Real.log 18 + 1) + 6.5) / 18 +
        (3 / (2 * Real.pi)) * (1 / 2 - Real.log (2 * Real.pi * Real.exp 1)) +
        (0.35 / 3 + 6.5) / 10000 + 0.001 +
        (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) / Real.pi + (0.35 * Real.log 18 + 6.5) / 18 ≤
      2.5) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hl2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl18_lo : (2.772 : ℝ) < Real.log 18 := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ 18 := by norm_num
    have := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at this; push_cast at this; linarith [this, hl2_lo]
  have hl18_hi : Real.log 18 < (2.894 : ℝ) := by
    have h18eq : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
    rw [h18eq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith [hl2_hi, log_three_lt]
  have hlpi_hi : Real.log Real.pi < (1.257 : ℝ) := by
    have hpi72 : Real.pi < 7 / 2 := by linarith [Real.pi_lt_d4]
    have := Real.log_lt_log Real.pi_pos hpi72
    rw [Real.log_div (by norm_num) (by norm_num)] at this
    linarith [this, log_seven_lt, hl2_lo]
  have hlc_lo : (2.833 : ℝ) < Real.log (2 * Real.pi * Real.exp 1) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
    linarith [hl2_lo, log_pi_gt]
  have hlc_hi : Real.log (2 * Real.pi * Real.exp 1) < (2.951 : ℝ) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
    linarith [hl2_hi, hlpi_hi]
  have hpi_inv_lo : 1 / 3.1416 ≤ 1 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
  have hpi_inv_hi : 1 / Real.pi ≤ 1 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  refine ⟨?_, ?_, ?_⟩
  · have ha : 3 / (4 * Real.pi) ≤ 3 / (4 * 3.1415) := by
      rw [show (3 : ℝ) / (4 * Real.pi) = (3 / 4) * (1 / Real.pi) by ring,
          show (3 : ℝ) / (4 * 3.1415) = (3 / 4) * (1 / 3.1415) by ring]
      exact mul_le_mul_of_nonneg_left hpi_inv_hi (by norm_num)
    have h2pi : (1 : ℝ) / (2 * 3.1416) ≤ 1 / (2 * Real.pi) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hpi_hi])
    have hb : 2.833 / (2 * 3.1416) ≤ Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) := by
      rw [show Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) =
            Real.log (2 * Real.pi * Real.exp 1) * (1 / (2 * Real.pi)) by ring,
          show (2.833 : ℝ) / (2 * 3.1416) = 2.833 * (1 / (2 * 3.1416)) by ring]
      exact mul_le_mul hlc_lo.le h2pi (by norm_num) (by linarith [hlc_lo])
    linarith [ha, hb]
  · have ha : 2.772 / 3.1416 ≤ Real.log 18 / Real.pi := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hl18_lo.le (inv_anti₀ Real.pi_pos hpi_hi.le) (by norm_num) (by linarith [hl18_lo])
    rw [show (27 : ℝ) / (25 * Real.pi) = (27 / 25) * (1 / Real.pi) by ring,
        show (3 : ℝ) / (2 * Real.pi) = (3 / 2) * (1 / Real.pi) by ring]
    linarith [ha, hpi_inv_lo, hpi_inv_hi]
  · have ha : (27 / (25 * Real.pi)) * (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) ≤
        (27 / (25 * 3.1415)) * (2.894 - 2.833) := by
      have hd2 : Real.log 18 - Real.log (2 * Real.pi * Real.exp 1) ≤ 2.894 - 2.833 := by linarith [hl18_hi, hlc_lo]
      rcases le_total 0 (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) with hnn | hnp
      · have hpi27 : 27 / (25 * Real.pi) ≤ 27 / (25 * 3.1415) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hpi_lo])
        exact mul_le_mul hpi27 hd2 hnn (by norm_num)
      · have hle0 : (27 / (25 * Real.pi)) * (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp
        exact hle0.trans (by norm_num)
    have hb : Real.log 18 * Real.log (2 * Real.pi * Real.exp 1) / Real.pi ≤
        (2.894 * 2.951) / 3.1415 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul hl18_hi.le hlc_hi.le (by linarith [hlc_lo]) (by linarith [hl18_lo]))
        (inv_anti₀ (by norm_num) hpi_lo.le) (by positivity) (by positivity)
    have hc : 2.772 ^ 2 / (2 * 3.1416) ≤ Real.log 18 ^ 2 / (2 * Real.pi) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hsq : (2.772 : ℝ) ^ 2 ≤ Real.log 18 ^ 2 := pow_le_pow_left₀ (by norm_num) hl18_lo.le 2
      exact mul_le_mul hsq (inv_anti₀ (by positivity) (by linarith [hpi_hi])) (by positivity) (by positivity)
    have hd : (3 / (2 * 3.1416)) * (1 / 2 - 2.833) ≥
        (3 / (2 * Real.pi)) * (1 / 2 - Real.log (2 * Real.pi * Real.exp 1)) := by
      have hpos : (3 : ℝ) / (2 * 3.1416) ≤ 3 / (2 * Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hpi_hi])
      have hmul : (3 : ℝ) / (2 * 3.1416) * (2.833 - 1 / 2) ≤
          (3 / (2 * Real.pi)) * (Real.log (2 * Real.pi * Real.exp 1) - 1 / 2) :=
        mul_le_mul hpos (by linarith [hlc_lo]) (by norm_num) (by positivity)
      linarith [hmul]
    have he : (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) / Real.pi ≤
        (2.951 - 2.772) / 3.1415 := by
      have hdiff : Real.log (2 * Real.pi * Real.exp 1) - Real.log 18 ≤ 2.951 - 2.772 := by linarith [hlc_hi, hl18_lo]
      rcases le_total 0 (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) with hnn | hnp
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul hdiff (inv_anti₀ (by norm_num) hpi_lo.le) (by positivity) (by norm_num)
      · have hle0 : (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) / Real.pi ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnp Real.pi_pos.le
        exact hle0.trans (by norm_num)
    linarith [ha, hb, hc, hd, he, hl18_hi]

private lemma log_sq_le_00345_sqrt {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    Real.log x ^ 2 ≤ 0.0345 * Real.sqrt x := by
  let y : ℝ := x / (10 : ℝ) ^ (8 : ℕ)
  have hy1 : 1 ≤ y := by dsimp [y]; rw [le_div_iff₀ (by norm_num)]; linarith [hx]
  have hy0 : 0 < y := by positivity
  have hy4_1 : 1 ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
  have hlog_y : Real.log y ≤ 4 * (y ^ (1 / 4 : ℝ) - 1) := by
    have h4 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ))
    rw [Real.log_rpow hy0] at h4
    linarith [h4]
  have hlog10_8 : Real.log ((10 : ℝ) ^ (8 : ℕ)) < 18.48 := by
    rw [Real.log_pow]
    have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hl2 : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hl5 : Real.log 5 < 1.61 := log_five_lt
    push_cast; linarith [hl2, hl5, hl10]
  have hx_eq : x = (10 : ℝ) ^ (8 : ℕ) * y := by dsimp [y]; ring
  have hlogx_le : Real.log x ≤ 18.48 * y ^ (1 / 4 : ℝ) := by
    rw [hx_eq, Real.log_mul (by norm_num) hy0.ne']
    nlinarith [hlog_y, hlog10_8, hy4_1]
  have hy_sq : (y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqx_eq : Real.sqrt x = 10000 * Real.sqrt y := by
    rw [hx_eq, Real.sqrt_mul (by norm_num),
      (show Real.sqrt ((10 : ℝ) ^ (8 : ℕ)) = 10000 by
        rw [show (10 : ℝ) ^ (8 : ℕ) = (10000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])]
  have hlx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx])
  calc Real.log x ^ 2 ≤ (18.48 * y ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlx_nn hlogx_le 2
    _ = 341.5104 * Real.sqrt y := by rw [mul_pow, hy_sq]; norm_num
    _ ≤ 342 * Real.sqrt y := by nlinarith [Real.sqrt_nonneg y]
    _ = 0.0342 * Real.sqrt x := by rw [hsqx_eq]; ring
    _ ≤ 0.0345 * Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]

private lemma zero_sum_numeric_combine {x : ℝ} {q : ℕ}
    (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hq : 3 ≤ q) (hqx : (q : ℝ) < Real.sqrt x)
    {S123 : ℝ}
    (hsum_raw : S123 ≤
      (3 * ((1 / 2) * Real.log q + 0.24) + (3 / 50) * dirCountMain q 18) +
      ((Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) ^ 2 -
          Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) +
        0.35 * ((Real.log ((q : ℝ) * 18) + 1) / 18) + 6.5 * (1 / 18)) +
      ((3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
        (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) / 10000) +
      0.001 -
      ((18 / Real.pi) * Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) -
        (0.35 * Real.log ((q : ℝ) * 18) + 6.5)) / 18) :
    Real.exp ((2 / Real.sqrt x) / 2) * S123 ≤
      Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) -
        0.212 * Real.log x + 1.182 * Real.log q + 2.52 := by
  let δ : ℝ := 2 / Real.sqrt x
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hl2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlx_lo : (18.018 : ℝ) ≤ Real.log x := by
    have h26 : (2 : ℝ) ^ (26 : ℕ) ≤ x := by
      have : (2 : ℝ) ^ (26 : ℕ) ≤ (10 : ℝ) ^ (8 : ℕ) := by norm_num
      exact this.trans hx
    have := Real.log_le_log (by positivity) h26
    rw [Real.log_pow] at this
    push_cast at this
    linarith [this, hl2_lo]
  have hlq_lo : (1.089 : ℝ) ≤ Real.log q := by
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hpow : (2 : ℝ) ^ (11 : ℕ) ≤ (q : ℝ) ^ (7 : ℕ) := by
      have : (2 : ℝ) ^ (11 : ℕ) ≤ (3 : ℝ) ^ (7 : ℕ) := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) hq3 7)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlg
    push_cast at hlg
    linarith [hlg, hl2_lo]
  have hlq_hi : Real.log q ≤ (1 / 2) * Real.log x := by
    have hlg := Real.log_le_log hq0 hqx.le
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hx0] at hlg
  have hlogx_sq_bd : Real.log x ^ 2 ≤ 0.0345 * Real.sqrt x := log_sq_le_00345_sqrt hx
  have hexp_le_add : Real.exp (δ / 2) ≤ 1 + δ := by
    have h1 : 1 - δ / 2 ≤ Real.exp (-(δ / 2)) := by
      have := Real.add_one_le_exp (-(δ / 2)); linarith [this]
    have h1p : 0 < 1 - δ / 2 := by linarith [hδ_le]
    have h2 : Real.exp (δ / 2) ≤ (1 - δ / 2)⁻¹ := by
      rw [Real.exp_neg] at h1
      rw [inv_eq_one_div, le_div_iff₀ h1p]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ / 2)).le
      rwa [mul_inv_cancel₀ (Real.exp_pos (δ / 2)).ne'] at hmul
    refine h2.trans ?_
    rw [inv_le_iff_one_le_mul₀ h1p]
    have hquad : (1 - δ / 2) * (1 + δ) = 1 + δ * (1 - δ) / 2 := by ring
    have hpos : 0 ≤ δ * (1 - δ) / 2 := by
      have : 0 ≤ 1 - δ := by linarith [hδ_le]
      positivity
    linarith [hquad, hpos]
  have hexp_le_c : Real.exp (δ / 2) ≤ 1.0002 := hexp_le_add.trans (by linarith [hδ_le])
  have hexp_ge_one : 1 ≤ Real.exp (δ / 2) := Real.one_le_exp (by positivity)
  have hlog18c_eq : Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) =
      Real.log q + Real.log 18 - Real.log (2 * Real.pi * Real.exp 1) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hq0.ne' (by norm_num)]
  have hlogsqc_eq : Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) =
      Real.log q + Real.log x / 2 - Real.log (2 * Real.pi * Real.exp 1) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hq0.ne' hsqx0.ne', Real.log_sqrt hx0.le]
  have hlogq18_eq : Real.log ((q : ℝ) * 18) = Real.log q + Real.log 18 :=
    Real.log_mul hq0.ne' (by norm_num)
  have hlogqsq_eq : Real.log ((q : ℝ) * Real.sqrt x) = Real.log q + Real.log x / 2 := by
    rw [Real.log_mul hq0.ne' hsqx0.ne', Real.log_sqrt hx0.le]
  have hdiff_sq_id :
      (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) ^ 2 -
        Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) =
      Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) -
        Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) * Real.log x -
        Real.log 18 / Real.pi * Real.log q +
        Real.log 18 * Real.log (2 * Real.pi * Real.exp 1) / Real.pi -
        Real.log 18 ^ 2 / (2 * Real.pi) := by
    rw [hlogsqc_eq, hlog18c_eq]; ring
  have hpi_inv_lo : 1 / 3.1416 ≤ 1 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi.le
  have hpi_inv_hi : 1 / Real.pi ≤ 1 / 3.1415 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo.le
  have hS123 : S123 ≤ (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) +
      (1.181 * Real.log q + 2.5 - 0.212 * Real.log x) := by
    have hexp_rhs :
        (3 * ((1 / 2) * Real.log q + 0.24) + (3 / 50) * dirCountMain q 18) +
        ((Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) ^ 2 -
            Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) +
          0.35 * ((Real.log ((q : ℝ) * 18) + 1) / 18) + 6.5 * (1 / 18)) +
        ((3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
          (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) / 10000) +
        0.001 -
        ((18 / Real.pi) * Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) -
          (0.35 * Real.log ((q : ℝ) * 18) + 6.5)) / 18 =
        (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) +
        ((3 / (4 * Real.pi) - Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) + 0.35 / 20000) * Real.log x) +
        ((3 / 2 + 27 / (25 * Real.pi) + 0.021 + 0.35 / 18 + 3 / (2 * Real.pi) + 0.35 / 10000 -
            Real.log 18 / Real.pi - 1 / Real.pi + 0.35 / 18) * Real.log q) +
        (0.72 + 0.39 + (27 / (25 * Real.pi)) * (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) +
          0.021 * Real.log 18 + Real.log 18 * Real.log (2 * Real.pi * Real.exp 1) / Real.pi -
          Real.log 18 ^ 2 / (2 * Real.pi) + (0.35 * (Real.log 18 + 1) + 6.5) / 18 +
          (3 / (2 * Real.pi)) * (1 / 2 - Real.log (2 * Real.pi * Real.exp 1)) +
          (0.35 / 3 + 6.5) / 10000 + 0.001 +
          (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) / Real.pi + (0.35 * Real.log 18 + 6.5) / 18) := by
      unfold dirCountMain
      rw [hdiff_sq_id, hlog18c_eq, hlogsqc_eq, hlogq18_eq, hlogqsq_eq]
      ring
    rcases zero_sum_coeff_bounds with ⟨hcx, hcq, hc0⟩
    have hfinal_lin :
        ((3 / (4 * Real.pi) - Real.log (2 * Real.pi * Real.exp 1) / (2 * Real.pi) + 0.35 / 20000) * Real.log x) +
        ((3 / 2 + 27 / (25 * Real.pi) + 0.021 + 0.35 / 18 + 3 / (2 * Real.pi) + 0.35 / 10000 -
            Real.log 18 / Real.pi - 1 / Real.pi + 0.35 / 18) * Real.log q) +
        (0.72 + 0.39 + (27 / (25 * Real.pi)) * (Real.log 18 - Real.log (2 * Real.pi * Real.exp 1)) +
          0.021 * Real.log 18 + Real.log 18 * Real.log (2 * Real.pi * Real.exp 1) / Real.pi -
          Real.log 18 ^ 2 / (2 * Real.pi) + (0.35 * (Real.log 18 + 1) + 6.5) / 18 +
          (3 / (2 * Real.pi)) * (1 / 2 - Real.log (2 * Real.pi * Real.exp 1)) +
          (0.35 / 3 + 6.5) / 10000 + 0.001 +
          (Real.log (2 * Real.pi * Real.exp 1) - Real.log 18) / Real.pi + (0.35 * Real.log 18 + 6.5) / 18) ≤
        1.181 * Real.log q + 2.5 - 0.212 * Real.log x := by
      have hlx0 : 0 ≤ Real.log x := by linarith [hlx_lo]
      have hlq0 : 0 ≤ Real.log q := by linarith [hlq_lo]
      have h1 := mul_le_mul_of_nonneg_right hcx hlx0
      have h2 := mul_le_mul_of_nonneg_right hcq hlq0
      linarith [h1, h2, hc0]
    rw [hexp_rhs] at hsum_raw
    linarith [hsum_raw, hfinal_lin]
  have hM2_le : Real.exp (δ / 2) * (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) ≤
      Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) + 0.01 := by
    have hM2_nn : 0 ≤ Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) := by
      have : 0 ≤ Real.log q := by linarith [hlq_lo]
      have : 0 ≤ Real.log x := by linarith [hlx_lo]
      positivity
    have h1 := mul_le_mul_of_nonneg_right hexp_le_add hM2_nn
    have hM2_bd : Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) ≤
        0.0345 * Real.sqrt x * (3 / (8 * 3.1415)) := by
      have hqlx : Real.log q * Real.log x ≤ (1 / 2) * Real.log x ^ 2 := by
        calc Real.log q * Real.log x ≤ ((1 / 2) * Real.log x) * Real.log x :=
              mul_le_mul_of_nonneg_right hlq_hi (by linarith [hlx_lo])
          _ = (1 / 2) * Real.log x ^ 2 := by ring
      have h2 : Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) ≤
          Real.log x ^ 2 * (3 / (8 * Real.pi)) := by
        have : Real.log q * Real.log x / (2 * Real.pi) ≤ ((1 / 2) * Real.log x ^ 2) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hqlx (by positivity)
        linarith [this, show Real.log x ^ 2 / (8 * Real.pi) + (1 / 2) * Real.log x ^ 2 / (2 * Real.pi) =
          Real.log x ^ 2 * (3 / (8 * Real.pi)) by ring]
      have h3 : Real.log x ^ 2 * (3 / (8 * Real.pi)) ≤ Real.log x ^ 2 * (3 / (8 * 3.1415)) := by
        have hpi8 : 3 / (8 * Real.pi) ≤ 3 / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hpi_lo])
        exact mul_le_mul_of_nonneg_left hpi8 (sq_nonneg _)
      have h4 : Real.log x ^ 2 * (3 / (8 * 3.1415)) ≤ (0.0345 * Real.sqrt x) * (3 / (8 * 3.1415)) :=
        mul_le_mul_of_nonneg_right hlogx_sq_bd (by norm_num)
      linarith [h2, h3, h4]
    have hδM2 : δ * (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) ≤ 0.01 := by
      calc δ * (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi))
          ≤ (2 / Real.sqrt x) * (0.0345 * Real.sqrt x * (3 / (8 * 3.1415))) :=
            mul_le_mul_of_nonneg_left hM2_bd hδ0.le
        _ = 2 * 0.0345 * (3 / (8 * 3.1415)) := by field_simp [hsqx0.ne']
        _ ≤ 0.01 := by norm_num
    linarith [h1, hδM2]
  have hpos_part : Real.exp (δ / 2) * (1.181 * Real.log q + 2.5) ≤ 1.0002 * (1.181 * Real.log q + 2.5) := by
    have : 0 ≤ 1.181 * Real.log q + 2.5 := by linarith [hlq_lo]
    exact mul_le_mul_of_nonneg_right hexp_le_c this
  have hneg_part : Real.exp (δ / 2) * (-0.212 * Real.log x) ≤ -0.212 * Real.log x := by
    have hnn : 0 ≤ 0.212 * Real.log x := mul_nonneg (by norm_num) (by linarith [hlx_lo])
    have hle : 0.212 * Real.log x ≤ Real.exp (δ / 2) * (0.212 * Real.log x) :=
      le_mul_of_one_le_left hnn hexp_ge_one
    linarith [hle]
  have htot : Real.exp (δ / 2) * ((Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) +
        (1.181 * Real.log q + 2.5 - 0.212 * Real.log x)) ≤
      Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi) -
        0.212 * Real.log x + 1.182 * Real.log q + 2.52 := by
    have hsplit : Real.exp (δ / 2) * ((Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) +
          (1.181 * Real.log q + 2.5 - 0.212 * Real.log x)) =
        Real.exp (δ / 2) * (Real.log x ^ 2 / (8 * Real.pi) + Real.log q * Real.log x / (2 * Real.pi)) +
        Real.exp (δ / 2) * (1.181 * Real.log q + 2.5) +
        Real.exp (δ / 2) * (-0.212 * Real.log x) := by ring
    rw [hsplit]
    linarith [hM2_le, hpos_part, hneg_part]
  exact (mul_le_mul_of_nonneg_left hS123 (Real.exp_pos _).le).trans htot

private lemma zero_sum_norm_tri
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    let δ : ℝ := 2 / Real.sqrt x
    let T : ℝ := x ^ 2
    let M : ℂ → ℂ := fun s =>
      ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) / ((δ : ℂ) * s)) ^ 2
    let w : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
    ∀ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) →
      ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ * M ρ / ρ‖ ≤
        Real.sqrt x * Real.exp (δ / 2) *
          ((∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))) +
           (∑ ρ ∈ Z.filter (fun ρ => 18 < |ρ.im| ∧ |ρ.im| ≤ Real.sqrt x), w ρ * (1 / |ρ.im|)) +
           (∑ ρ ∈ Z.filter (fun ρ => Real.sqrt x < |ρ.im| ∧ |ρ.im| ≤ T), w ρ * (x / |ρ.im| ^ 3))) := by
  intro δ T M w Z hZ
  classical
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hT0_ge : (18 : ℝ) ≤ Real.sqrt x := by linarith [hsqx_ge]
  have hw_nn : ∀ ρ, 0 ≤ w ρ := fun ρ => Nat.cast_nonneg _
  have hρ_info : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ ρ ≠ 0 ∧
      ‖(x : ℂ) ^ ρ * M ρ / ρ‖ ≤ Real.sqrt x * Real.exp (δ / 2) *
        (if |ρ.im| ≤ Real.sqrt x then 1 / Real.sqrt (1 / 4 + ρ.im ^ 2)
         else (x : ℝ) / |ρ.im| ^ 3) := by
    intro ρ hρ
    have hmem := (hZ ρ).mp hρ
    have hre := GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχ hmem.1 hmem.2.1 hmem.2.2.2
    have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have hM := (Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρ0).2
    have hM_eq : ∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (ρ * (v : ℂ)) = M ρ :=
      (Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρ0).1
    rw [hM_eq] at hM
    have hre_abs : |ρ.re| = 1 / 2 := by rw [hre]; norm_num
    rw [hre_abs] at hM
    have hxp : ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre, Real.sqrt_eq_rpow]
    have hnorm_ρ : ‖ρ‖ = Real.sqrt (1 / 4 + ρ.im ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hre]
      congr 1; ring
    have him_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    refine ⟨hre, hρ0, ?_⟩
    rw [norm_div, norm_mul, hxp]
    split_ifs with hle
    · have hM1 : ‖M ρ‖ ≤ Real.exp (δ * (1 / 2)) := hM.trans (min_le_left _ _)
      rw [show δ * (1 / 2) = δ / 2 by ring] at hM1
      rw [hnorm_ρ, mul_assoc, div_eq_mul_inv (Real.sqrt x * ‖M ρ‖) _,
        div_eq_mul_inv 1 _, one_mul]
      have : Real.sqrt x * ‖M ρ‖ * (Real.sqrt (1 / 4 + ρ.im ^ 2))⁻¹ ≤
          Real.sqrt x * Real.exp (δ / 2) * (Real.sqrt (1 / 4 + ρ.im ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1 hsqx0.le) (by positivity)
      simpa only [one_div, mul_assoc] using this
    · have hgt : Real.sqrt x < |ρ.im| := lt_of_not_ge hle
      have him0 : 0 < |ρ.im| := hsqx0.trans hgt
      have hM2 : ‖M ρ‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * ‖ρ‖ ^ 2) := by
        have := hM.trans (min_le_right _ _)
        rwa [show δ * (1 / 2) = δ / 2 by ring] at this
      have hnorm3 : |ρ.im| ^ 3 ≤ ‖ρ‖ ^ 3 := pow_le_pow_left₀ him0.le him_le 3
      have h4d : 4 / δ ^ 2 = x := by
        dsimp [δ]; rw [div_pow, div_div_eq_mul_div]; field_simp [hx0.le]; rw [Real.sq_sqrt hx0.le]; ring
      have hbd1 : ‖M ρ‖ / ‖ρ‖ ≤ Real.exp (δ / 2) * (x / |ρ.im| ^ 3) := by
        calc ‖M ρ‖ / ‖ρ‖
            ≤ (4 * Real.exp (δ / 2) / (δ ^ 2 * ‖ρ‖ ^ 2)) / ‖ρ‖ :=
              div_le_div_of_nonneg_right hM2 (norm_nonneg _)
          _ = Real.exp (δ / 2) * ((4 / δ ^ 2) / ‖ρ‖ ^ 3) := by ring
          _ = Real.exp (δ / 2) * (x / ‖ρ‖ ^ 3) := by rw [h4d]
          _ ≤ Real.exp (δ / 2) * (x / |ρ.im| ^ 3) := by gcongr
      calc Real.sqrt x * ‖M ρ‖ / ‖ρ‖ = Real.sqrt x * (‖M ρ‖ / ‖ρ‖) := by ring
        _ ≤ Real.sqrt x * (Real.exp (δ / 2) * (x / |ρ.im| ^ 3)) :=
            mul_le_mul_of_nonneg_left hbd1 hsqx0.le
        _ = Real.sqrt x * Real.exp (δ / 2) * (x / |ρ.im| ^ 3) := by ring
  have hterm_le : ∀ ρ ∈ Z,
      ‖((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ * M ρ / ρ‖ ≤
        Real.sqrt x * Real.exp (δ / 2) *
          (if |ρ.im| ≤ Real.sqrt x then w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))
           else w ρ * (x / |ρ.im| ^ 3)) := by
    intro ρ hρ
    have hbd := (hρ_info ρ hρ).2.2
    have hmul : ‖((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ * M ρ / ρ‖ =
        w ρ * ‖(x : ℂ) ^ ρ * M ρ / ρ‖ := by
      rw [mul_div_assoc, mul_assoc, norm_mul, Complex.norm_natCast, ← mul_div_assoc]
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hbd (hw_nn ρ)
    refine h1.trans_eq ?_
    split_ifs <;> ring
  have hsum1 : ‖∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) * (x : ℂ) ^ ρ * M ρ / ρ‖ ≤
      Real.sqrt x * Real.exp (δ / 2) *
        ∑ ρ ∈ Z, (if |ρ.im| ≤ Real.sqrt x then w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))
          else w ρ * (x / |ρ.im| ^ 3)) := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let Z1 := Z.filter (fun ρ => |ρ.im| ≤ 18)
  let Z2 := Z.filter (fun ρ => 18 < |ρ.im| ∧ |ρ.im| ≤ Real.sqrt x)
  let Z3 := Z.filter (fun ρ => Real.sqrt x < |ρ.im| ∧ |ρ.im| ≤ T)
  have hdisj12 : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro ρ h1 h2
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2.1]
  have hdisj123 : Disjoint (Z1 ∪ Z2) Z3 := by
    rw [Finset.disjoint_left]; intro ρ h1 h3
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
    rw [Finset.mem_filter] at h3
    rcases h1 with h1' | h2'
    · linarith [h1'.2, h3.2.1]
    · linarith [h2'.2.2, h3.2.1]
  have hunion : Z = (Z1 ∪ Z2) ∪ Z3 := by
    ext ρ
    simp only [Z1, Z2, Z3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      have himT : |ρ.im| ≤ T := ((hZ ρ).mp hρ).2.2.1
      rcases le_or_gt |ρ.im| 18 with h18 | h18
      · exact Or.inl (Or.inl ⟨hρ, h18⟩)
      · rcases le_or_gt |ρ.im| (Real.sqrt x) with hsq | hsq
        · exact Or.inl (Or.inr ⟨hρ, h18, hsq⟩)
        · exact Or.inr ⟨hρ, hsq, himT⟩
    · rintro ((⟨hρ, _⟩ | ⟨hρ, _⟩) | ⟨hρ, _⟩) <;> exact hρ
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  refine add_le_add (add_le_add (Finset.sum_le_sum fun ρ hρ => ?_) (Finset.sum_le_sum fun ρ hρ => ?_))
    (Finset.sum_le_sum fun ρ hρ => ?_)
  · rw [Finset.mem_filter] at hρ
    rw [if_pos (hρ.2.trans hT0_ge)]
  · rw [Finset.mem_filter] at hρ
    rw [if_pos hρ.2.2]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn ρ)
    have him0 : 0 < |ρ.im| := by linarith [hρ.2.1]
    have hle_rt : |ρ.im| ≤ Real.sqrt (1 / 4 + ρ.im ^ 2) := by
      rw [← Real.sqrt_sq him0.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_abs ρ.im])
    exact div_le_div_of_nonneg_left (by norm_num) him0 hle_rt
  · rw [Finset.mem_filter] at hρ
    rw [if_neg (not_le.mpr hρ.2.1)]

private lemma zero_sum_NT_bd {x : ℝ} {q : ℕ}
    (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hq : 3 ≤ q) (hqx : (q : ℝ) < Real.sqrt x)
    {NT : ℝ} (hNT : NT ≤ dirCountMain q (x ^ 2)) :
    NT * (x / (x ^ 2) ^ 3) ≤ 0.001 := by
  let T : ℝ := x ^ 2
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hTx : x / T ^ 3 = 1 / x ^ 5 := by dsimp [T]; field_simp [hx0.ne']
  change NT * (x / T ^ 3) ≤ 0.001
  rw [hTx]
  have hlog_qt : Real.log ((q : ℝ) * T) ≤ 3 * Real.log x := by
    have hqt_le : (q : ℝ) * T ≤ x ^ 3 := by
      have hq_le_x : (q : ℝ) ≤ x := by
        have : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x, hsqx_ge]
        linarith [hqx, this]
      dsimp [T]; nlinarith [sq_nonneg x, hq_le_x, hx0]
    calc Real.log ((q : ℝ) * T) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) hqt_le
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  have hlog_m : Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤ 3 * Real.log x := by
    have h1 : (q : ℝ) * T / (2 * Real.pi * Real.exp 1) ≤ (q : ℝ) * T := by
      refine div_le_self (by positivity) ?_
      have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (1 : ℝ) ≤ 2 * 3 * 2 := by norm_num
        _ ≤ 2 * Real.pi * Real.exp 1 := by gcongr
    exact (Real.log_le_log (by positivity) h1).trans hlog_qt
  have hlogx_bd : Real.log x ≤ 4 * (x ^ (1 / 4 : ℝ)) := by
    have h4 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    rw [Real.log_rpow hx0] at h4
    linarith [h4]
  have hx4 : x ^ (1 / 4 : ℝ) ≤ x := by
    calc x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hx]) (by norm_num)
      _ = x := Real.rpow_one x
  have hNT_le : NT ≤ 5 * x ^ 3 := by
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have hdiv_pi : T / Real.pi ≤ T / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi3
    have hm1 : (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) ≤
        (T / 3) * (3 * Real.log x) := by
      have hlnn : 0 ≤ Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) := by
        refine Real.log_nonneg ?_
        have h2pe : 2 * Real.pi * Real.exp 1 ≤ 20 := by
          have hpi := Real.pi_lt_d4; have hexp := Real.exp_one_lt_d9
          calc 2 * Real.pi * Real.exp 1 ≤ 2 * 3.1416 * 2.7182818286 := by gcongr
            _ ≤ 20 := by norm_num
        have hT10 : (100 : ℝ) ≤ T := by dsimp [T]; nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
        rw [le_div_iff₀ (by positivity)]
        nlinarith [show (3 : ℝ) ≤ q by exact_mod_cast hq, hT10, h2pe]
      exact mul_le_mul hdiv_pi hlog_m hlnn (by positivity)
    have hm2 : (T / 3) * (3 * Real.log x) ≤ 4 * x ^ 3 := by
      dsimp [T]; nlinarith [hlogx_bd, hx4, hx0]
    have hrem : 0.35 * Real.log ((q : ℝ) * T) + 6.5 ≤ x ^ 3 := by
      have hle4x : Real.log x ≤ 4 * x := by linarith [hlogx_bd, hx4]
      nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx, hlog_qt, hle4x]
    unfold dirCountMain at hNT
    dsimp [T] at hm1 hm2 hrem
    linarith [hNT, hm1, hm2, hrem]
  have h1 : NT * (1 / x ^ 5) ≤ (5 * x ^ 3) * (1 / x ^ 5) :=
    mul_le_mul_of_nonneg_right hNT_le (by positivity)
  have h2 : (5 * x ^ 3) * (1 / x ^ 5) = 5 / x ^ 2 := by field_simp [hx0.ne']
  have h3 : 5 / x ^ 2 ≤ 0.001 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  linarith [h1, h2, h3]

private lemma zero_sum_explicit_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hqx : (q : ℝ) < Real.sqrt x) :
    let δ : ℝ := 2 / Real.sqrt x
    let T : ℝ := x ^ 2
    let M : ℂ → ℂ := fun s =>
      ((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) / ((δ : ℂ) * s)) ^ 2
    ∀ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ DirichletCharacter.LFunction χ s = 0) →
      ‖∑ ρ ∈ Z, ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) *
          (x : ℂ) ^ ρ * M ρ / ρ‖ ≤
        Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) +
          Real.log q * Real.log x / (2 * Real.pi) -
          0.212 * Real.log x + 1.182 * Real.log q + 2.52) := by
  intro δ T M Z hZ
  classical
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by
    dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hT0_ge : (18 : ℝ) ≤ Real.sqrt x := by linarith
  have hT_ge : Real.sqrt x ≤ T := by
    dsimp [T]
    have h1 : 1 ≤ x := by linarith
    have hsq1 : Real.sqrt x ≤ x := by
      nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
    exact hsq1.trans (le_self_pow₀ h1 (by norm_num))
  have hT2 : 2 ≤ T := by linarith
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  let w : ℂ → ℝ := fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)
  have hw_nn : ∀ ρ, 0 ≤ w ρ := fun ρ => Nat.cast_nonneg _
  have hnorm_tri := zero_sum_norm_tri hGRH hχ hx Z hZ
  dsimp only at hnorm_tri
  -- Now bound each of the 3 sums using `sum_k2_le_of_grh` and `dir_zero_count_all`
  let N : ℝ → ℝ := fun t => ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ t), w ρ
  have hN_bd : ∀ t : ℝ, 2 ≤ t → t ≤ T →
      |N t - (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1))| ≤
        0.35 * Real.log ((q : ℝ) * t) + 6.5 := by
    intro t ht2 htT
    obtain ⟨Zt, hZt, hZt_bd⟩ := DirichletCircleMajorant.dir_zero_count_all hq2 hχ ht2
    have hfeq : Z.filter (fun ρ => |ρ.im| ≤ t) = Zt := by
      ext ρ
      rw [Finset.mem_filter, hZ, hZt]
      constructor
      · rintro ⟨⟨h1, h2, _, h3⟩, h4⟩; exact ⟨h1, h2, h4, h3⟩
      · rintro ⟨h1, h2, h4, h3⟩; exact ⟨⟨h1, h2, h4.trans htT, h3⟩, h4⟩
    have hNeq : N t = ((∑ ρ ∈ Zt, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      dsimp only [N, w]; rw [hfeq, Nat.cast_sum]
    rwa [hNeq]
  have hN_upper : ∀ t : ℝ, 2 ≤ t → t ≤ T → N t ≤ dirCountMain q t := fun t ht2 htT => by
    have := (le_abs_self _).trans (hN_bd t ht2 htT)
    unfold dirCountMain; linarith
  have hN_lower : ∀ t : ℝ, 2 ≤ t → t ≤ T →
      (t / Real.pi) * Real.log ((q : ℝ) * t / (2 * Real.pi * Real.exp 1)) -
        (0.35 * Real.log ((q : ℝ) * t) + 6.5) ≤ N t := fun t ht2 htT => by
    have := (neg_le_abs _).trans (hN_bd t ht2 htT)
    linarith
  have hk2_sum : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))) ≤
      3 * ((1 / 2) * Real.log q + 0.24) + (3 / 50) * dirCountMain q 18 := by
    have hZ18 : ∀ s ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), 0 < s.re ∧ s.re < 1 ∧ χ.LFunction s = 0 := by
      intro s hs
      have hsZ := (hZ s).mp (Finset.mem_filter.mp hs).1
      exact ⟨hsZ.1, hsZ.2.1, hsZ.2.2.2⟩
    have hk2 := sum_k2_le_of_grh hGRH hq2 hχ (Z.filter (fun ρ => |ρ.im| ≤ 18)) hZ18
    have h1 : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))) ≤
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), (w ρ * (3 * k2 ρ.im) + w ρ * (3 / 50)) :=
      Finset.sum_le_sum fun ρ _ => by
        calc w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))
            ≤ w ρ * (3 * k2 ρ.im + 3 / 50) := mul_le_mul_of_nonneg_left (inv_sqrt_quarter_le_three_k2_add _) (hw_nn ρ)
          _ = w ρ * (3 * k2 ρ.im) + w ρ * (3 / 50) := by ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
    have h2 : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * (3 * k2 ρ.im)) =
        3 * ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * k2 ρ.im := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have hN18 := hN_upper 18 (by norm_num) (by linarith)
    dsimp only [N] at hN18
    linarith [h1, h2, hk2, hN18]
  -- Abel summation on [18, √x] and [√x, T]
  have habel1 := abel_sum_filter Z w hT0_ge (fun t : ℝ => 1 / t) (fun t : ℝ => -(1 / t ^ 2))
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0).congr_deriv (by dsimp; ring))
    (ContinuousOn.neg (continuousOn_const.div (continuous_pow 2).continuousOn fun t ht h =>
      by rw [sq_eq_zero_iff] at h; linarith [ht.1]))
  have hint_MN1 := integral_dirCountMain_div_sq hq1 (by norm_num : (0 : ℝ) < 18) hT0_ge
  have hmono1 : (∫ t in (18 : ℝ)..Real.sqrt x, N t * -(-(1 / t ^ 2))) ≤
      ∫ t in (18 : ℝ)..Real.sqrt x, dirCountMain q t / t ^ 2 := by
    refine intervalIntegral.integral_mono_on hT0_ge ?_ hint_MN1.1 fun t ht => ?_
    · simpa [N] using habel1.1
    · have ht2 : 2 ≤ t := by linarith [ht.1]
      have htT : t ≤ T := ht.2.trans hT_ge
      have hnt := hN_upper t ht2 htT
      have hneg : -(-(1 / t ^ 2)) = 1 / t ^ 2 := by ring
      rw [hneg, mul_one_div]
      exact div_le_div_of_nonneg_right hnt (by positivity)
  have habel2 := abel_sum_filter Z w hT_ge (fun t : ℝ => x / t ^ 3) (fun t : ℝ => -(3 * x / t ^ 4))
    (fun t ht => by
      have ht0 : t ≠ 0 := by linarith [ht.1, hsqx0]
      have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t :=
        (hasDerivAt_pow 3 t).congr_deriv (by norm_num)
      have hdiv := (hasDerivAt_const t x).div hpow (pow_ne_zero 3 ht0)
      refine hdiv.congr_deriv ?_
      field_simp [ht0]; ring)
    (ContinuousOn.neg ((continuousOn_const).div (continuous_pow 4).continuousOn fun t ht h =>
      by rw [pow_eq_zero_iff (by norm_num)] at h; linarith [ht.1, hsqx0]))
  have hint_MN2 := integral_dirCountMain_mul_three_div_fourth hq1 hsqx0 hT_ge
  have hmono2 : (∫ t in Real.sqrt x..T, N t * -(-(3 * x / t ^ 4))) ≤
      x * ∫ t in Real.sqrt x..T, dirCountMain q t * (3 / t ^ 4) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT_ge ?_ (hint_MN2.1.const_mul x) fun t ht => ?_
    · simpa [N] using habel2.1
    · have ht2 : 2 ≤ t := by linarith [ht.1, hT0_ge]
      have hnt := hN_upper t ht2 ht.2
      have heq1 : N t * -(-(3 * x / t ^ 4)) = N t * (3 * x / t ^ 4) := by ring
      have heq2 : x * (dirCountMain q t * (3 / t ^ 4)) = dirCountMain q t * (3 * x / t ^ 4) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hnt (by positivity)
  -- Combine the 2 Abel sum equations: note N(√x) * (1/√x) and -N(√x) * (x / √x^3) CANCEL!
  have hcancel_sqx : N (Real.sqrt x) * (1 / Real.sqrt x) - N (Real.sqrt x) * (x / Real.sqrt x ^ 3) = 0 := by
    have hsq : Real.sqrt x ^ 3 = Real.sqrt x * x := by
      calc Real.sqrt x ^ 3 = Real.sqrt x * Real.sqrt x ^ 2 := by ring
        _ = Real.sqrt x * x := by rw [Real.sq_sqrt hx0.le]
    rw [hsq]; field_simp [hsqx0.ne']; ring
  have hN18_lo : ((18 / Real.pi) * Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) -
      (0.35 * Real.log ((q : ℝ) * 18) + 6.5)) / 18 ≤ N 18 * (1 / 18) := by
    have := hN_lower 18 (by norm_num) (by linarith [hT0_ge, hT_ge])
    linarith [this]
  have hNT_bd : N T * (x / T ^ 3) ≤ 0.001 := zero_sum_NT_bd hx hq hqx (hN_upper T hT2 le_rfl)
  have hlog_qt0_pos : 0 ≤ Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ (by positivity)]
    have h2pe : 2 * Real.pi * Real.exp 1 ≤ 20 := by
      have hpi := Real.pi_lt_d4; have hexp := Real.exp_one_lt_d9
      calc 2 * Real.pi * Real.exp 1 ≤ 2 * 3.1416 * 2.7182818286 := by gcongr
        _ ≤ 20 := by norm_num
    have hmul : (3 : ℝ) * 10000 ≤ (q : ℝ) * Real.sqrt x :=
      mul_le_mul (by exact_mod_cast hq) hsqx_ge (by norm_num) (by positivity)
    linarith [h2pe, hmul]
  have hlog_qt_pos : 0 ≤ Real.log ((q : ℝ) * Real.sqrt x) := by
    refine Real.log_nonneg ?_
    have hmul : (3 : ℝ) * 10000 ≤ (q : ℝ) * Real.sqrt x :=
      mul_le_mul (by exact_mod_cast hq) hsqx_ge (by norm_num) (by positivity)
    linarith [hmul]
  have hlog_qT_pos : 0 ≤ Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) := by
    refine Real.log_nonneg ?_
    have h2pe : 2 * Real.pi * Real.exp 1 ≤ 20 := by
      have hpi := Real.pi_lt_d4; have hexp := Real.exp_one_lt_d9
      calc 2 * Real.pi * Real.exp 1 ≤ 2 * 3.1416 * 2.7182818286 := by gcongr
        _ ≤ 20 := by norm_num
    have hT10 : 100 ≤ T := by dsimp [T]; nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    rw [le_div_iff₀ (by positivity)]
    have hmul : (3 : ℝ) * 100 ≤ (q : ℝ) * T :=
      mul_le_mul (by exact_mod_cast hq) hT10 (by norm_num) (by positivity)
    linarith [h2pe, hmul]
  have hlog_qT_nn : 0 ≤ Real.log ((q : ℝ) * T) := by
    refine Real.log_nonneg ?_
    have hmul : (3 : ℝ) * 2 ≤ (q : ℝ) * T :=
      mul_le_mul (by exact_mod_cast hq) hT2 (by norm_num) (by positivity)
    linarith [hmul]
  have hMN1_le : ∫ t in (18 : ℝ)..Real.sqrt x, dirCountMain q t / t ^ 2 ≤
      (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) ^ 2 -
        Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) +
        0.35 * ((Real.log ((q : ℝ) * 18) + 1) / 18) + 6.5 * (1 / 18) := by
    rw [hint_MN1.2]
    have h1 : 0 ≤ (Real.log ((q : ℝ) * Real.sqrt x) + 1) / Real.sqrt x := by positivity
    have h2 : 0 ≤ 1 / Real.sqrt x := by positivity
    linarith [h1, h2]
  have hMN2_le : x * ∫ t in Real.sqrt x..T, dirCountMain q t * (3 / t ^ 4) ≤
      (3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
        (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) / 10000 := by
    rw [hint_MN2.2]
    have hsq3 : x / Real.sqrt x ^ 3 = 1 / Real.sqrt x := by
      have h3 : Real.sqrt x ^ 3 = Real.sqrt x * x := by
        calc Real.sqrt x ^ 3 = Real.sqrt x * Real.sqrt x ^ 2 := by ring
          _ = Real.sqrt x * x := by rw [Real.sq_sqrt hx0.le]
      rw [h3]; field_simp [hsqx0.ne']
    have hsq2 : x / Real.sqrt x ^ 2 = 1 := by
      rw [Real.sq_sqrt hx0.le]; exact div_self hx0.ne'
    have h1 : 0 ≤ (Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) + 1 / 2) / T ^ 2 := by positivity
    have h2 : 0 ≤ (Real.log ((q : ℝ) * T) + 1 / 3) / T ^ 3 := by positivity
    have h3 : 0 ≤ 1 / T ^ 3 := by positivity
    have hmul_le : x * ((3 / (2 * Real.pi)) *
        ((Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) / Real.sqrt x ^ 2 -
          (Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) + 1 / 2) / T ^ 2) +
        0.35 * ((Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) / Real.sqrt x ^ 3 -
          (Real.log ((q : ℝ) * T) + 1 / 3) / T ^ 3) +
        6.5 * (1 / Real.sqrt x ^ 3 - 1 / T ^ 3)) ≤
      (3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) *
          (x / Real.sqrt x ^ 2) +
        (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) * (x / Real.sqrt x ^ 3) := by
      have hxnn : 0 ≤ x := hx0.le
      have hs1 : (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) / Real.sqrt x ^ 2 -
          (Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) + 1 / 2) / T ^ 2 ≤
          (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) / Real.sqrt x ^ 2 :=
        sub_le_self _ h1
      have hs2 : (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) / Real.sqrt x ^ 3 -
          (Real.log ((q : ℝ) * T) + 1 / 3) / T ^ 3 ≤
          (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) / Real.sqrt x ^ 3 :=
        sub_le_self _ h2
      have hs3 : 1 / Real.sqrt x ^ 3 - 1 / T ^ 3 ≤ 1 / Real.sqrt x ^ 3 := sub_le_self _ h3
      calc x * _ ≤ x * ((3 / (2 * Real.pi)) *
            ((Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) / Real.sqrt x ^ 2) +
            0.35 * ((Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) / Real.sqrt x ^ 3) +
            6.5 * (1 / Real.sqrt x ^ 3)) := by gcongr
        _ = _ := by ring
    rw [hsq2, hsq3, mul_one] at hmul_le
    have hinv_le : 1 / Real.sqrt x ≤ 1 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx_ge
    have hcoeff_nn : 0 ≤ 0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5 := by positivity
    calc x * _ ≤ (3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
          (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) * (1 / Real.sqrt x) := hmul_le
      _ ≤ (3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
          (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) * (1 / 10000) := by
          gcongr
      _ = _ := by ring
  have hsum_raw :
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 18), w ρ * (1 / Real.sqrt (1 / 4 + ρ.im ^ 2))) +
      (∑ ρ ∈ Z.filter (fun ρ => 18 < |ρ.im| ∧ |ρ.im| ≤ Real.sqrt x), w ρ * (1 / |ρ.im|)) +
      (∑ ρ ∈ Z.filter (fun ρ => Real.sqrt x < |ρ.im| ∧ |ρ.im| ≤ T), w ρ * (x / |ρ.im| ^ 3)) ≤
      (3 * ((1 / 2) * Real.log q + 0.24) + (3 / 50) * dirCountMain q 18) +
      ((Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) ^ 2 -
          Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) ^ 2) / (2 * Real.pi) +
        0.35 * ((Real.log ((q : ℝ) * 18) + 1) / 18) + 6.5 * (1 / 18)) +
      ((3 / (2 * Real.pi)) * (Real.log ((q : ℝ) * Real.sqrt x / (2 * Real.pi * Real.exp 1)) + 1 / 2) +
        (0.35 * (Real.log ((q : ℝ) * Real.sqrt x) + 1 / 3) + 6.5) / 10000) +
      0.001 -
      ((18 / Real.pi) * Real.log ((q : ℝ) * 18 / (2 * Real.pi * Real.exp 1)) -
        (0.35 * Real.log ((q : ℝ) * 18) + 6.5)) / 18 := by
    have h1 := hk2_sum
    have h2 := habel1.2
    have h3 := habel2.2
    dsimp only [N] at h2 h3 hcancel_sqx hN18_lo hNT_bd
    linarith [h1, h2, h3, hmono1, hmono2, hMN1_le, hMN2_le, hcancel_sqx, hN18_lo, hNT_bd]
  have hcomb := zero_sum_numeric_combine hx hq hqx hsum_raw
  refine hnorm_tri.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcomb hsqx0.le

/-! ## Part 4: Mod-6 quadratic-spline unsmoothing -/

private noncomputable def windowPhi (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1
  else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2)
  else 0

private noncomputable def wLo (x δ t : ℝ) : ℝ :=
  (max 0 (Real.log (t / x) + δ)) ^ 2 / (2 * δ ^ 2)

private noncomputable def wHi (x δ t : ℝ) : ℝ :=
  (max 0 (δ - Real.log (t / x))) ^ 2 / (2 * δ ^ 2)

private lemma prime_power_mod6 {n : ℕ} (hn : IsPrimePow n) :
    Nat.mod n 6 = 1 ∨ Nat.mod n 6 = 5 ∨ (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 ^ k) := by
  rw [isPrimePow_nat_iff] at hn
  rcases hn with ⟨p, k, hp, hkpos, rfl⟩
  by_cases hp2 : p = 2
  · subst hp2; exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  by_cases hp3 : p = 3
  · subst hp3; exact Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))
  have hmodp : Nat.mod p 6 = 1 ∨ Nat.mod p 6 = 5 := by
    have hp2' : ¬ 2 ∣ p := fun h => hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm
    have hp3' : ¬ 3 ∣ p := fun h => hp3 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm
    have hdiv : 6 * (p / 6) + Nat.mod p 6 = p := Nat.div_add_mod p 6
    have hlt := Nat.mod_lt p (by norm_num : 0 < 6)
    have hcases : ∀ m : ℕ, m < 6 → m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 :=
      fun m hm => by omega
    rcases hcases (Nat.mod p 6) hlt with h | h | h | h | h | h
    · exfalso; exact hp2' ⟨3 * (p / 6), by linarith [hdiv, h]⟩
    · exact Or.inl h
    · exfalso; exact hp2' ⟨3 * (p / 6) + 1, by linarith [hdiv, h]⟩
    · exfalso; exact hp3' ⟨2 * (p / 6) + 1, by linarith [hdiv, h]⟩
    · exfalso; exact hp2' ⟨3 * (p / 6) + 2, by linarith [hdiv, h]⟩
    · exact Or.inr h
  have hmodpk : Nat.mod (p ^ k) 6 = 1 ∨ Nat.mod (p ^ k) 6 = 5 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hmodp
      · have ih' := ih (Nat.pos_of_ne_zero hk0)
        rw [pow_succ]
        have hmul : Nat.mod (p ^ k * p) 6 = Nat.mod (Nat.mod (p ^ k) 6 * Nat.mod p 6) 6 :=
          Nat.mul_mod (p ^ k) p 6
        rw [hmul]
        rcases ih' with h | h <;> rcases hmodp with h1 | h1 <;> simp [h, h1]
  rcases hmodpk with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s₁ ∩ s₂, 0 ≤ f a) :
    (∑ a ∈ s₁ ∪ s₂, f a) ≤ (∑ a ∈ s₁, f a) + (∑ a ∈ s₂, f a) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg hf
  linarith

private lemma sum_pow_in_window_le {b : ℕ} (hb : 2 ≤ b) {A : ℕ} (hA : 1 ≤ A) {L R : ℝ}
    (hL : 0 < L) (hRL : R < 2 * L) (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (C : ℝ)
    (hf_le : ∀ n ∈ Finset.Icc A ⌊R⌋₊, L < (n : ℝ) → f n ≤ C) (hC : 0 ≤ C)
    [DecidablePred (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = b ^ k)] :
    (∑ n ∈ (Finset.Icc A ⌊R⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = b ^ k), f n) ≤ C := by
  let S := (Finset.Icc A ⌊R⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = b ^ k)
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n1 hn1 n2 hn2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      obtain ⟨k1, rfl⟩ := h1.2
      obtain ⟨k2, rfl⟩ := h2.2
      have hk : k1 < k2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt
      have hpow : 2 * b ^ k1 ≤ b ^ k2 := by
        have hmul : b * b ^ k1 ≤ b ^ k2 := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by omega) hk
        nlinarith
      have hmem2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1
      have hR0 : 0 ≤ R := by
        by_contra hR
        rw [Nat.floor_of_nonpos (le_of_lt (not_le.mp hR))] at hmem2
        omega
      have hn2R : ((b ^ k2 : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr hmem2.2).trans (Nat.floor_le hR0)
      have h2L : 2 * L < 2 * ((b ^ k1 : ℕ) : ℝ) := by linarith [h1.1]
      have hpow_r : 2 * ((b ^ k1 : ℕ) : ℝ) ≤ ((b ^ k2 : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    · have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      obtain ⟨k1, rfl⟩ := h1.2
      obtain ⟨k2, rfl⟩ := h2.2
      have hk : k2 < k1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt
      have hpow : 2 * b ^ k2 ≤ b ^ k1 := by
        have hmul : b * b ^ k2 ≤ b ^ k1 := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by omega) hk
        nlinarith
      have hmem1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1
      have hR0 : 0 ≤ R := by
        by_contra hR
        rw [Nat.floor_of_nonpos (le_of_lt (not_le.mp hR))] at hmem1
        omega
      have hn1R : ((b ^ k1 : ℕ) : ℝ) ≤ R := (Nat.cast_le.mpr hmem1.2).trans (Nat.floor_le hR0)
      have h2L : 2 * L < 2 * ((b ^ k2 : ℕ) : ℝ) := by linarith [h2.1]
      have hpow_r : 2 * ((b ^ k2 : ℕ) : ℝ) ≤ ((b ^ k1 : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
  by_cases hemp : S = ∅
  · change (∑ n ∈ S, f n) ≤ C; rw [hemp, Finset.sum_empty]; exact hC
  · rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨n0, hn0⟩
    have hn0_mem : n0 ∈ S := by
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rwa [← Finset.mem_singleton.mp (hn0 hm)]
    change (∑ n ∈ S, f n) ≤ C
    calc ∑ n ∈ S, f n
        ≤ ∑ n ∈ {n0}, f n := Finset.sum_le_sum_of_subset_of_nonneg hn0 (fun _ _ _ => hf_nn _)
      _ = f n0 := Finset.sum_singleton _ _
      _ ≤ C := hf_le n0 (Finset.mem_filter.mp hn0_mem).1 (Finset.mem_filter.mp hn0_mem).2.1

private lemma sum_mod6_inc_le_integral {r : ℕ} (hr : r < 6) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc A (B + 12)))
    (hg_mono : ∀ ⦃u v : ℝ⦄, A ≤ u → u ≤ v → v ≤ B + 12 → g u ≤ g v)
    (hg_nn : ∀ ⦃u : ℝ⦄, A ≤ u → g u ≥ 0) :
    (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊B⌋₊).filter (fun n : ℕ => A < (n : ℝ) ∧ Nat.mod n 6 = r), g n) ≤
      (1 / 6 : ℝ) * ∫ t in A..(B + 12), g t := by
  let S := (Finset.Icc (1 : ℕ) ⌊B⌋₊).filter (fun n : ℕ => A < (n : ℝ) ∧ Nat.mod n 6 = r)
  let k_lo : ℕ := if A < 6 * ((⌊A⌋₊ / 6 : ℕ) : ℝ) + (r : ℝ) then ⌊A⌋₊ / 6 else ⌊A⌋₊ / 6 + 1
  let k_hi : ℕ := ⌊B⌋₊ / 6
  have hk_lo_gt : A < 6 * (k_lo : ℝ) + (r : ℝ) := by
    dsimp only [k_lo]
    split_ifs with h
    · exact h
    · have hfl : A < (⌊A⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one A
      have hdiv : ⌊A⌋₊ < 6 * (⌊A⌋₊ / 6 + 1) := by omega
      have : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ ((6 * (⌊A⌋₊ / 6 + 1) : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at this ⊢
      linarith [show (0 : ℝ) ≤ r by positivity]
  rcases eq_or_ne S ∅ with hS | hS_ne
  · change (∑ n ∈ S, g n) ≤ (1 / 6 : ℝ) * ∫ t in A..(B + 12), g t
    rw [hS, Finset.sum_empty]
    have hint : IntervalIntegrable g volume A (B + 12) := hg_cont.intervalIntegrable_of_Icc (by linarith)
    have hnn : 0 ≤ ∫ t in A..(B + 12), g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht => hg_nn ht.1
    positivity
  · have hmem_le : ∀ n ∈ S, k_lo ≤ n / 6 ∧ n / 6 ≤ k_hi := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hAn : A < (n : ℝ) := hn.2.1
      have hflA : ⌊A⌋₊ < n := (Nat.floor_lt hA).mpr hAn
      have hmod : n = 6 * (n / 6) + r := by
        have hda : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
        rw [hn.2.2] at hda; linarith
      constructor
      · dsimp only [k_lo]
        split_ifs with h
        · exact Nat.div_le_div_right hflA.le
        · by_contra hlt
          have heq : n / 6 = ⌊A⌋₊ / 6 := by
            have := Nat.div_le_div_right (c := 6) hflA.le; omega
          apply h
          have : (n : ℝ) = 6 * ((⌊A⌋₊ / 6 : ℕ) : ℝ) + (r : ℝ) := by
            exact_mod_cast (by rw [← heq]; exact hmod)
          linarith
      · exact Nat.div_le_div_right hn.1.2
    have hlo_le_hi : k_lo ≤ k_hi := by
      obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hS_ne
      exact (hmem_le n hn).1.trans (hmem_le n hn).2
    let a : ℕ → ℝ := fun j => 6 * ((k_lo + j : ℕ) : ℝ) + (r : ℝ)
    let Nlen : ℕ := k_hi - k_lo + 1
    have ha0 : A ≤ a 0 := by dsimp [a]; simpa using hk_lo_gt.le
    have haN : a Nlen ≤ B + 12 := by
      dsimp [a, Nlen]
      have hlen : k_lo + (k_hi - k_lo + 1) = k_hi + 1 := by omega
      rw [hlen]
      have h6 : 6 * k_hi ≤ ⌊B⌋₊ := Nat.mul_div_le ⌊B⌋₊ 6
      have h6r : (6 * (k_hi + 1) + r : ℝ) ≤ (⌊B⌋₊ : ℝ) + 12 := by
        have : 6 * (k_hi + 1) + r ≤ ⌊B⌋₊ + 12 := by omega
        exact_mod_cast this
      have hflB : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (hA.trans hAB)
      push_cast at h6r ⊢
      linarith
    have ha_mono : ∀ j ≤ Nlen, a j ≤ a (j + 1) := fun j _ => by
      dsimp [a]; push_cast; linarith
    have ha_bounds : ∀ j < Nlen, A ≤ a j ∧ a (j + 1) ≤ B + 12 := by
      intro j hj
      have hj1 : a 0 ≤ a j := by dsimp [a]; push_cast; nlinarith
      have hj2 : a (j + 1) ≤ a Nlen := by
        dsimp [a]
        have : k_lo + (j + 1) ≤ k_lo + Nlen := by omega
        have : ((k_lo + (j + 1) : ℕ) : ℝ) ≤ ((k_lo + Nlen : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨ha0.trans hj1, hj2.trans haN⟩
    have hterm : ∀ n ∈ S, g n ≤ (1 / 6 : ℝ) * ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t := by
      intro n hn
      have hn_info := Finset.mem_filter.mp hn
      have hmem := hmem_le n hn
      have hmod : n = 6 * (n / 6) + r := by
        have hda : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
        rw [hn_info.2.2] at hda; linarith
      have ha_eq : a (n / 6 - k_lo) = (n : ℝ) := by
        dsimp [a]
        have h1 := hmem.1
        have hk : k_lo + (n / 6 - k_lo) = n / 6 := by omega
        rw [hk]
        exact_mod_cast hmod.symm
      have ha_eq1 : a (n / 6 - k_lo + 1) = (n : ℝ) + 6 := by
        dsimp [a]
        have h1 := hmem.1
        have hk : k_lo + (n / 6 - k_lo + 1) = n / 6 + 1 := by omega
        rw [hk]; push_cast
        have hnr : (n : ℝ) = 6 * ((n / 6 : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hmod
        linarith
      have hj : n / 6 - k_lo < Nlen := by
        have h1 := hmem.1; have h2 := hmem.2; dsimp [Nlen]; omega
      have hbd := ha_bounds _ hj
      have hint : IntervalIntegrable g volume (n : ℝ) ((n : ℝ) + 6) :=
        (hg_cont.mono (Icc_subset_Icc (ha_eq ▸ hbd.1) (ha_eq1 ▸ hbd.2))).intervalIntegrable_of_Icc (by linarith)
      have hmono_int : (∫ _ in (n : ℝ)..((n : ℝ) + 6), g n) ≤ ∫ t in (n : ℝ)..((n : ℝ) + 6), g t :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
          fun t ht => hg_mono hn_info.2.1.le ht.1 (ht.2.trans (ha_eq1 ▸ hbd.2))
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (n : ℝ) + 6 - (n : ℝ) = 6 by ring] at hmono_int
      rw [ha_eq, ha_eq1]
      linarith
    have hinj : Set.InjOn (fun n => n / 6 - k_lo) S := by
      intro n1 hn1 n2 hn2 heq
      have h1 := (hmem_le n1 hn1).1
      have h2 := (hmem_le n2 hn2).1
      have hd : n1 / 6 = n2 / 6 := by
        have := congrArg (· + k_lo) heq
        simpa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] using this
      have hm1 := (Finset.mem_filter.mp hn1).2.2
      have hm2 := (Finset.mem_filter.mp hn2).2.2
      have hda1 : 6 * (n1 / 6) + Nat.mod n1 6 = n1 := Nat.div_add_mod n1 6
      have hda2 : 6 * (n2 / 6) + Nat.mod n2 6 = n2 := Nat.div_add_mod n2 6
      rw [hd, hm1, ← hm2] at hda1
      linarith
    have himg : S.image (fun n => n / 6 - k_lo) ⊆ Finset.range Nlen := by
      intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]
      have h1 := (hmem_le n hn).1
      have h2 := (hmem_le n hn).2
      dsimp [Nlen]; omega
    have hint_adj : ∀ j < Nlen, IntervalIntegrable g volume (a j) (a (j + 1)) := fun j hj =>
      (hg_cont.mono (Icc_subset_Icc (ha_bounds j hj).1 (ha_bounds j hj).2)).intervalIntegrable_of_Icc
        (ha_mono j hj.le)
    calc ∑ n ∈ S, g n
        ≤ ∑ n ∈ S, (1 / 6 : ℝ) * ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t :=
          Finset.sum_le_sum hterm
      _ = (1 / 6 : ℝ) * ∑ n ∈ S, ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t := by
          rw [Finset.mul_sum]
      _ = (1 / 6 : ℝ) * ∑ j ∈ S.image (fun n => n / 6 - k_lo), ∫ t in a j..a (j + 1), g t := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / 6 : ℝ) * ∑ j ∈ Finset.range Nlen, ∫ t in a j..a (j + 1), g t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun j hj _ => ?_) (by norm_num)
          rw [Finset.mem_range] at hj
          exact intervalIntegral.integral_nonneg (ha_mono j hj.le) fun t ht =>
            hg_nn ((ha_bounds j hj).1.trans ht.1)
      _ = (1 / 6 : ℝ) * ∫ t in a 0..a Nlen, g t := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint_adj]
      _ ≤ (1 / 6 : ℝ) * ∫ t in A..(B + 12), g t := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have ha_0N : a 0 ≤ a Nlen := by
            dsimp [a]
            push_cast
            linarith [show (0 : ℝ) ≤ Nlen by positivity]
          have hint_0_N : IntervalIntegrable g volume (a 0) (a Nlen) :=
            (hg_cont.mono (Icc_subset_Icc ha0 haN)).intervalIntegrable_of_Icc ha_0N
          have hint_A_0 : IntervalIntegrable g volume A (a 0) :=
            (hg_cont.mono (Icc_subset_Icc le_rfl (ha_0N.trans haN))).intervalIntegrable_of_Icc ha0
          have hint_N_B : IntervalIntegrable g volume (a Nlen) (B + 12) :=
            (hg_cont.mono (Icc_subset_Icc (ha0.trans ha_0N) le_rfl)).intervalIntegrable_of_Icc haN
          have hsplit1 : (∫ t in A..(B + 12), g t) =
              (∫ t in A..(a 0), g t) + (∫ t in (a 0)..(a Nlen), g t) + (∫ t in (a Nlen)..(B + 12), g t) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals (hint_A_0.trans hint_0_N) hint_N_B,
              ← intervalIntegral.integral_add_adjacent_intervals hint_A_0 hint_0_N]
          have hnn1 : 0 ≤ ∫ t in A..(a 0), g t :=
            intervalIntegral.integral_nonneg ha0 fun t ht => hg_nn ht.1
          have hnn2 : 0 ≤ ∫ t in (a Nlen)..(B + 12), g t :=
            intervalIntegral.integral_nonneg haN fun t ht => hg_nn (ha0.trans (ha_0N.trans ht.1))
          linarith

private lemma sum_mod6_dec_le_integral {r : ℕ} (hr : r < 6) {A B : ℝ} (hA : 6 ≤ A) (hAB : A ≤ B)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Icc (A - 6) (B + 6)))
    (hg_anti : ∀ ⦃u v : ℝ⦄, A - 6 ≤ u → u ≤ v → v ≤ B + 6 → g v ≤ g u)
    (hg_nn : ∀ ⦃u : ℝ⦄, A - 6 ≤ u → g u ≥ 0) :
    (∑ n ∈ (Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊).filter (fun n : ℕ => Nat.mod n 6 = r), g n) ≤
      (1 / 6 : ℝ) * ∫ t in (A - 6)..(B + 6), g t := by
  let S := (Finset.Icc (⌊A⌋₊ + 1) ⌊B⌋₊).filter (fun n : ℕ => Nat.mod n 6 = r)
  let k_lo : ℕ := if ⌊A⌋₊ + 1 ≤ 6 * ((⌊A⌋₊ + 1) / 6) + r then (⌊A⌋₊ + 1) / 6 else (⌊A⌋₊ + 1) / 6 + 1
  let k_hi : ℕ := ⌊B⌋₊ / 6
  rcases eq_or_ne S ∅ with hS | hS_ne
  · change (∑ n ∈ S, g n) ≤ (1 / 6 : ℝ) * ∫ t in (A - 6)..(B + 6), g t
    rw [hS, Finset.sum_empty]
    have hnn : 0 ≤ ∫ t in (A - 6)..(B + 6), g t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht => hg_nn ht.1
    positivity
  · have hmem_le : ∀ n ∈ S, k_lo ≤ n / 6 ∧ n / 6 ≤ k_hi := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      constructor
      · dsimp only [k_lo]
        split_ifs with h
        · exact Nat.div_le_div_right hn.1.1
        · have hda : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
          rw [hn.2] at hda
          by_contra hlt
          have hle : n / 6 ≤ (⌊A⌋₊ + 1) / 6 := by omega
          exact h (by omega)
      · exact Nat.div_le_div_right hn.1.2
    have hlo_le_hi : k_lo ≤ k_hi := by
      obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hS_ne
      exact (hmem_le n hn).1.trans (hmem_le n hn).2
    let a : ℕ → ℝ := fun j => 6 * ((k_lo + j : ℕ) : ℝ) + (r : ℝ) - 6
    let Nlen : ℕ := k_hi - k_lo + 1
    have ha0 : A - 6 ≤ a 0 := by
      dsimp [a]
      have h1 : ⌊A⌋₊ + 1 ≤ 6 * k_lo + r := by
        dsimp only [k_lo]
        split_ifs with h
        · exact h
        · have hda : 6 * ((⌊A⌋₊ + 1) / 6) + Nat.mod (⌊A⌋₊ + 1) 6 = ⌊A⌋₊ + 1 := Nat.div_add_mod _ 6
          have hlt := Nat.mod_lt (⌊A⌋₊ + 1) (by norm_num : 0 < 6)
          omega
      have hfl : A < (⌊A⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one A
      have h2 : (⌊A⌋₊ + 1 : ℝ) ≤ 6 * (k_lo : ℝ) + (r : ℝ) := by exact_mod_cast h1
      push_cast
      linarith [hfl, h2]
    have haN : a Nlen ≤ B + 6 := by
      dsimp [a, Nlen]
      have hlen : k_lo + (k_hi - k_lo + 1) = k_hi + 1 := by omega
      rw [hlen]
      have h6 : 6 * k_hi ≤ ⌊B⌋₊ := Nat.mul_div_le ⌊B⌋₊ 6
      have hflB : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
      have h6r' : (6 * ((k_hi + 1 : ℕ) : ℝ) + (r : ℝ) - 6) ≤ (⌊B⌋₊ : ℝ) + 5 := by
        have hnat : 6 * (k_hi + 1) + r ≤ ⌊B⌋₊ + 11 := by omega
        have : (6 * ((k_hi + 1 : ℕ) : ℝ) + (r : ℝ)) ≤ (⌊B⌋₊ : ℝ) + 11 := by exact_mod_cast hnat
        linarith
      linarith
    have ha_mono : ∀ j ≤ Nlen, a j ≤ a (j + 1) := fun j _ => by
      dsimp [a]; push_cast; linarith
    have ha_bounds : ∀ j < Nlen, A - 6 ≤ a j ∧ a (j + 1) ≤ B + 6 := by
      intro j hj
      have hj1 : a 0 ≤ a j := by dsimp [a]; push_cast; nlinarith
      have hj2 : a (j + 1) ≤ a Nlen := by
        dsimp [a]
        have : k_lo + (j + 1) ≤ k_lo + Nlen := by omega
        have : ((k_lo + (j + 1) : ℕ) : ℝ) ≤ ((k_lo + Nlen : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      exact ⟨ha0.trans hj1, hj2.trans haN⟩
    have hterm : ∀ n ∈ S, g n ≤ (1 / 6 : ℝ) * ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t := by
      intro n hn
      have hn_info := Finset.mem_filter.mp hn
      have hmem := hmem_le n hn
      have hmod : n = 6 * (n / 6) + r := by
        have hda := Nat.div_add_mod n 6
        change 6 * (n / 6) + Nat.mod n 6 = n at hda
        rw [hn_info.2] at hda; linarith
      have ha_eq : a (n / 6 - k_lo) = (n : ℝ) - 6 := by
        dsimp [a]
        have hk : k_lo + (n / 6 - k_lo) = n / 6 := by have := hmem.1; omega
        rw [hk]
        have hnr : (n : ℝ) = 6 * ((n / 6 : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hmod
        linarith
      have ha_eq1 : a (n / 6 - k_lo + 1) = (n : ℝ) := by
        dsimp [a]
        have hk : k_lo + (n / 6 - k_lo + 1) = n / 6 + 1 := by have := hmem.1; omega
        rw [hk]; push_cast
        have hnr : (n : ℝ) = 6 * ((n / 6 : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hmod
        linarith
      have hj : n / 6 - k_lo < Nlen := by
        have h1 := hmem.1; have h2 := hmem.2; dsimp [Nlen]; omega
      have hbd := ha_bounds _ hj
      have hn_le_B6 : (n : ℝ) ≤ B + 6 := ha_eq1 ▸ hbd.2
      have hint : IntervalIntegrable g volume ((n : ℝ) - 6) (n : ℝ) :=
        (hg_cont.mono (Icc_subset_Icc (ha_eq ▸ hbd.1) hn_le_B6)).intervalIntegrable_of_Icc (by linarith)
      have hmono_int : (∫ _ in ((n : ℝ) - 6)..(n : ℝ), g n) ≤ ∫ t in ((n : ℝ) - 6)..(n : ℝ), g t :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
          fun t ht => hg_anti ((ha_eq ▸ hbd.1).trans ht.1) ht.2 hn_le_B6
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (n : ℝ) - ((n : ℝ) - 6) = 6 by ring] at hmono_int
      rw [ha_eq, ha_eq1]
      linarith
    have hinj : Set.InjOn (fun n => n / 6 - k_lo) S := by
      intro n1 hn1 n2 hn2 heq
      have h1 := (hmem_le n1 hn1).1
      have h2 := (hmem_le n2 hn2).1
      have hd : n1 / 6 = n2 / 6 := by
        have := congrArg (· + k_lo) heq
        simpa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] using this
      have hm1 := (Finset.mem_filter.mp hn1).2
      have hm2 := (Finset.mem_filter.mp hn2).2
      have hda1 := Nat.div_add_mod n1 6
      have hda2 := Nat.div_add_mod n2 6
      change 6 * (n1 / 6) + Nat.mod n1 6 = n1 at hda1
      change 6 * (n2 / 6) + Nat.mod n2 6 = n2 at hda2
      rw [hd, hm1, ← hm2] at hda1
      linarith
    have himg : S.image (fun n => n / 6 - k_lo) ⊆ Finset.range Nlen := by
      intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]
      have h1 := (hmem_le n hn).1
      have h2 := (hmem_le n hn).2
      dsimp [Nlen]; omega
    have hint_adj : ∀ j < Nlen, IntervalIntegrable g volume (a j) (a (j + 1)) := fun j hj =>
      (hg_cont.mono (Icc_subset_Icc (ha_bounds j hj).1 (ha_bounds j hj).2)).intervalIntegrable_of_Icc
        (ha_mono j hj.le)
    calc ∑ n ∈ S, g n
        ≤ ∑ n ∈ S, (1 / 6 : ℝ) * ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t :=
          Finset.sum_le_sum hterm
      _ = (1 / 6 : ℝ) * ∑ n ∈ S, ∫ t in a (n / 6 - k_lo)..a (n / 6 - k_lo + 1), g t := by
          rw [Finset.mul_sum]
      _ = (1 / 6 : ℝ) * ∑ j ∈ S.image (fun n => n / 6 - k_lo), ∫ t in a j..a (j + 1), g t := by
          rw [Finset.sum_image hinj]
      _ ≤ (1 / 6 : ℝ) * ∑ j ∈ Finset.range Nlen, ∫ t in a j..a (j + 1), g t := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun j hj _ => ?_) (by norm_num)
          rw [Finset.mem_range] at hj
          exact intervalIntegral.integral_nonneg (ha_mono j hj.le) fun t ht =>
            hg_nn ((ha_bounds j hj).1.trans ht.1)
      _ = (1 / 6 : ℝ) * ∫ t in a 0..a Nlen, g t := by
          rw [intervalIntegral.sum_integral_adjacent_intervals hint_adj]
      _ ≤ (1 / 6 : ℝ) * ∫ t in (A - 6)..(B + 6), g t := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have ha_0N : a 0 ≤ a Nlen := by
            dsimp [a]
            have hle_k : ((k_lo : ℕ) : ℝ) ≤ ((k_lo + Nlen : ℕ) : ℝ) := by
              exact_mod_cast (by omega : k_lo ≤ k_lo + Nlen)
            linarith
          have hint_0_N : IntervalIntegrable g volume (a 0) (a Nlen) :=
            (hg_cont.mono (Icc_subset_Icc ha0 haN)).intervalIntegrable_of_Icc ha_0N
          have hint_A_0 : IntervalIntegrable g volume (A - 6) (a 0) :=
            (hg_cont.mono (Icc_subset_Icc le_rfl (ha_0N.trans haN))).intervalIntegrable_of_Icc ha0
          have hint_N_B : IntervalIntegrable g volume (a Nlen) (B + 6) :=
            (hg_cont.mono (Icc_subset_Icc (ha0.trans ha_0N) le_rfl)).intervalIntegrable_of_Icc haN
          have hsplit1 : (∫ t in (A - 6)..(B + 6), g t) =
              (∫ t in (A - 6)..(a 0), g t) + (∫ t in (a 0)..(a Nlen), g t) + (∫ t in (a Nlen)..(B + 6), g t) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals (hint_A_0.trans hint_0_N) hint_N_B,
              ← intervalIntegral.integral_add_adjacent_intervals hint_A_0 hint_0_N]
          have hnn1 : 0 ≤ ∫ t in (A - 6)..(a 0), g t :=
            intervalIntegral.integral_nonneg ha0 fun t ht => hg_nn ht.1
          have hnn2 : 0 ≤ ∫ t in (a Nlen)..(B + 6), g t :=
            intervalIntegral.integral_nonneg haN fun t ht => hg_nn (ha0.trans (ha_0N.trans ht.1))
          linarith

private lemma wLo_integral_bd {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    let δ : ℝ := 2 / Real.sqrt x
    let L : ℝ := x * Real.exp (-δ)
    (∫ t in L..(x + 12), wLo x δ t) ≤ x * δ / 6 + 12 := by
  intro δ L
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hL0 : 0 < L := by positivity
  have hLx : L ≤ x := by
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hwLo_le_1 : ∀ t : ℝ, L ≤ t → t ≤ x + 12 → wLo x δ t ≤ 1 := by
    intro t _ ht
    unfold wLo
    have hlog : Real.log (t / x) ≤ 12 / x := by
      have ht0 : 0 < t := by
        have hL1 : 1 ≤ L := by
          have : 1 / 2 ≤ Real.exp (-δ) := by
            have := Real.add_one_le_exp (-δ); linarith
          dsimp [L]; nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
        linarith
      calc Real.log (t / x) ≤ t / x - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hx0)
        _ ≤ (x + 12) / x - 1 := by gcongr
        _ = 12 / x := by field_simp [hx0.ne']; ring
    have h12 : 12 / x ≤ 0.01 * δ := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hsqx0]
      nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx, hsqx_ge, Real.mul_self_sqrt hx0.le]
    have hmax : max 0 (Real.log (t / x) + δ) ≤ 1.01 * δ := by
      refine max_le (by positivity) (by linarith)
    rw [div_le_one (by positivity)]
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    nlinarith [sq_nonneg δ]
  have hwLo_cont : ContinuousOn (wLo x δ) (Icc L (x + 12)) := by
    unfold wLo
    refine (ContinuousOn.pow ((continuous_const.max continuous_id).comp_continuousOn ?_) 2).div_const _
    refine (ContinuousOn.log (continuousOn_id.div_const x) fun t ht => ?_).add continuousOn_const
    exact div_ne_zero (hL0.trans_le ht.1).ne' hx0.ne'
  have hi_Lx : IntervalIntegrable (wLo x δ) volume L x :=
    (hwLo_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hLx
  have hi_x12 : IntervalIntegrable (wLo x δ) volume x (x + 12) :=
    (hwLo_cont.mono (Icc_subset_Icc hLx le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit : (∫ t in L..(x + 12), wLo x δ t) =
      (∫ t in L..x, wLo x δ t) + (∫ t in x..(x + 12), wLo x δ t) :=
    (intervalIntegral.integral_add_adjacent_intervals hi_Lx hi_x12).symm
  have h12_bd : (∫ t in x..(x + 12), wLo x δ t) ≤ 12 := by
    have hle : (∫ t in x..(x + 12), wLo x δ t) ≤ ∫ _ in x..(x + 12), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hi_x12 intervalIntegrable_const
        fun t ht => hwLo_le_1 t (hLx.trans ht.1) ht.2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  let L0 : ℝ := x * (1 - δ)
  have hL0_le : L0 ≤ L := by
    dsimp [L0, L]
    exact mul_le_mul_of_nonneg_left (by have := Real.add_one_le_exp (-δ); linarith) hx0.le
  have hL0_x : L0 ≤ x := by dsimp [L0]; nlinarith
  let polyLo : ℝ → ℝ := fun t => (t / x - 1 + δ) ^ 2 / (2 * δ ^ 2)
  have hpoly_cont : ContinuousOn polyLo (Icc L0 x) :=
    ((continuousOn_id.div_const x).sub continuousOn_const |>.add continuousOn_const |>.pow 2).div_const _
  have hi_poly : IntervalIntegrable polyLo volume L0 x := hpoly_cont.intervalIntegrable_of_Icc hL0_x
  have hi_L0L : IntervalIntegrable polyLo volume L0 L :=
    (hpoly_cont.mono (Icc_subset_Icc le_rfl hLx)).intervalIntegrable_of_Icc hL0_le
  have hi_Lx_poly : IntervalIntegrable polyLo volume L x :=
    (hpoly_cont.mono (Icc_subset_Icc hL0_le le_rfl)).intervalIntegrable_of_Icc hLx
  have hLx_bd : (∫ t in L..x, wLo x δ t) ≤ ∫ t in L0..x, polyLo t := by
    have h1 : (∫ t in L..x, wLo x δ t) ≤ ∫ t in L..x, polyLo t := by
      refine intervalIntegral.integral_mono_on hLx hi_Lx hi_Lx_poly fun t ht => ?_
      unfold wLo polyLo
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) ?_ 2) (by positivity)
      have ht0 : 0 < t := hL0.trans_le ht.1
      have hlog_le : Real.log (t / x) + δ ≤ t / x - 1 + δ := by
        linarith [Real.log_le_sub_one_of_pos (div_pos ht0 hx0)]
      have hlog_nn : 0 ≤ Real.log (t / x) + δ := by
        have h1 : Real.exp (-δ) ≤ t / x := (le_div_iff₀ hx0).mpr (by dsimp [L] at ht; linarith [ht.1])
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rw [Real.log_exp] at h2
        linarith [h2]
      rw [max_eq_right hlog_nn]
      exact hlog_le
    have h2 : 0 ≤ ∫ t in L0..L, polyLo t :=
      intervalIntegral.integral_nonneg hL0_le fun _ _ => by dsimp [polyLo]; positivity
    have h3 := intervalIntegral.integral_add_adjacent_intervals hi_L0L hi_Lx_poly
    linarith
  have hpoly_val : (∫ t in L0..x, polyLo t) = x * δ / 6 := by
    let F : ℝ → ℝ := fun t => x * (t / x - 1 + δ) ^ 3 / (6 * δ ^ 2)
    have hd : ∀ t ∈ Set.uIcc L0 x, HasDerivAt F (polyLo t) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => s / x - 1 + δ) (x⁻¹) t := by
        simpa using (((hasDerivAt_id t).div_const x).sub_const 1).add_const δ
      have hp3 := hlin.pow 3
      refine ((hp3.const_mul x).div_const (6 * δ ^ 2)).congr_deriv ?_
      dsimp [polyLo]
      field_simp [hx0.ne', hδ0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_poly]
    dsimp [F, L0]
    field_simp [hx0.ne', hδ0.ne']
    ring
  linarith

private lemma wHi_integral_bd {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    let δ : ℝ := 2 / Real.sqrt x
    let R : ℝ := Real.exp δ * x
    (∫ t in (x - 6)..(R + 6), wHi x δ t) ≤ R * δ / 6 + 6 := by
  intro δ R
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hexp_ge : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
  have hR_ge : x ≤ R := by dsimp [R]; nlinarith
  have hwHi_le_1 : ∀ t : ℝ, x - 6 ≤ t → t ≤ R + 6 → wHi x δ t ≤ 1 := by
    intro t ht _
    unfold wHi
    have hx6 : 0 < x - 6 := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    have ht0 : 0 < t := hx6.trans_le ht
    have hlog : -(12 / x) ≤ Real.log (t / x) := by
      have h1 : Real.log (x / t) ≤ x / t - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 ht0)
      have h2 : Real.log (x / t) = -Real.log (t / x) := by
        rw [Real.log_div hx0.ne' ht0.ne', Real.log_div ht0.ne' hx0.ne']; ring
      have h3 : x / t - 1 ≤ 6 / (x - 6) := by
        rw [sub_le_iff_le_add, div_le_iff₀ ht0]
        nlinarith [div_mul_cancel₀ (6 : ℝ) hx6.ne']
      have h4 : 6 / (x - 6) ≤ 12 / x := by
        rw [div_le_div_iff₀ hx6 hx0]
        linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
      linarith
    have h12 : 12 / x ≤ 0.01 * δ := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hsqx0]
      nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx, hsqx_ge, Real.mul_self_sqrt hx0.le]
    have hmax : max 0 (δ - Real.log (t / x)) ≤ 1.01 * δ := by
      refine max_le (by positivity) (by linarith)
    rw [div_le_one (by positivity)]
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    nlinarith [sq_nonneg δ]
  have hwHi_cont : ContinuousOn (wHi x δ) (Icc (x - 6) (R + 6)) := by
    unfold wHi
    have hx6 : 0 < x - 6 := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    refine (ContinuousOn.pow ((continuous_const.max continuous_id).comp_continuousOn ?_) 2).div_const _
    refine continuousOn_const.sub (ContinuousOn.log (continuousOn_id.div_const x) fun t ht => ?_)
    exact div_ne_zero (hx6.trans_le ht.1).ne' hx0.ne'
  have hi_x6_x : IntervalIntegrable (wHi x δ) volume (x - 6) x :=
    (hwHi_cont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi_x_R6 : IntervalIntegrable (wHi x δ) volume x (R + 6) :=
    (hwHi_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hi_xR : IntervalIntegrable (wHi x δ) volume x R :=
    (hwHi_cont.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc hR_ge
  have hi_RR6 : IntervalIntegrable (wHi x δ) volume R (R + 6) :=
    (hwHi_cont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit : (∫ t in (x - 6)..(R + 6), wHi x δ t) =
      (∫ t in (x - 6)..x, wHi x δ t) + (∫ t in x..R, wHi x δ t) + (∫ t in R..(R + 6), wHi x δ t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_x6_x hi_x_R6,
      ← intervalIntegral.integral_add_adjacent_intervals hi_xR hi_RR6]
    ring
  have hx6_bd : (∫ t in (x - 6)..x, wHi x δ t) ≤ 6 := by
    have hle : (∫ t in (x - 6)..x, wHi x δ t) ≤ ∫ _ in (x - 6)..x, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) hi_x6_x intervalIntegrable_const
        fun t ht => hwHi_le_1 t ht.1 (ht.2.trans (by linarith))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hRR6_zero : (∫ t in R..(R + 6), wHi x δ t) = 0 := by
    have hae : ∀ᵐ t ∂volume, t ∈ Ι R (R + 6) → wHi x δ t = (0 : ℝ) := by
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      unfold wHi
      have h1 : Real.exp δ ≤ t / x := (le_div_iff₀ hx0).mpr (by dsimp [R] at ht; linarith [ht.1])
      have h2 : δ ≤ Real.log (t / x) := by
        have := Real.log_le_log (Real.exp_pos δ) h1
        rwa [Real.log_exp] at this
      rw [max_eq_left (by linarith)]; norm_num
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  let R0 : ℝ := x + R * δ
  have hR_le_R0 : R ≤ R0 := by
    dsimp [R, R0]
    have h1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    have h2 : Real.exp δ * (1 - δ) ≤ 1 := by
      calc Real.exp δ * (1 - δ) ≤ Real.exp δ * Real.exp (-δ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hx_le_R0 : x ≤ R0 := hR_ge.trans hR_le_R0
  let polyHi : ℝ → ℝ := fun t => (δ - (t - x) / R) ^ 2 / (2 * δ ^ 2)
  have hRpos : 0 < R := by positivity
  have hpoly_cont : ContinuousOn polyHi (Icc x R0) :=
    ((continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const R)).pow 2).div_const _
  have hi_poly : IntervalIntegrable polyHi volume x R0 := hpoly_cont.intervalIntegrable_of_Icc hx_le_R0
  have hi_xR_poly : IntervalIntegrable polyHi volume x R :=
    (hpoly_cont.mono (Icc_subset_Icc le_rfl hR_le_R0)).intervalIntegrable_of_Icc hR_ge
  have hi_RR0_poly : IntervalIntegrable polyHi volume R R0 :=
    (hpoly_cont.mono (Icc_subset_Icc hR_ge le_rfl)).intervalIntegrable_of_Icc hR_le_R0
  have hxR_bd : (∫ t in x..R, wHi x δ t) ≤ ∫ t in x..R0, polyHi t := by
    have h1 : (∫ t in x..R, wHi x δ t) ≤ ∫ t in x..R, polyHi t := by
      refine intervalIntegral.integral_mono_on hR_ge hi_xR hi_xR_poly fun t ht => ?_
      unfold wHi polyHi
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) ?_ 2) (by positivity)
      have ht0 : 0 < t := hx0.trans_le ht.1
      have hlog_ge : (t - x) / R ≤ Real.log (t / x) := by
        have hlogxt : Real.log (x / t) ≤ x / t - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 ht0)
        have hneg : Real.log (x / t) = -Real.log (t / x) := by
          rw [Real.log_div hx0.ne' ht0.ne', Real.log_div ht0.ne' hx0.ne']; ring
        have hxt : (t - x) / t = 1 - x / t := by field_simp [ht0.ne']
        have hdiv : (t - x) / R ≤ (t - x) / t :=
          div_le_div_of_nonneg_left (by linarith [ht.1]) ht0 ht.2
        linarith
      have hnn : 0 ≤ δ - Real.log (t / x) := by
        have hle : t / x ≤ Real.exp δ := (div_le_iff₀ hx0).mpr (by dsimp [R] at ht; linarith [ht.2])
        have := Real.log_le_log (div_pos ht0 hx0) hle
        rw [Real.log_exp] at this
        linarith [this]
      rw [max_eq_right hnn]
      linarith [hlog_ge]
    have h2 : 0 ≤ ∫ t in R..R0, polyHi t :=
      intervalIntegral.integral_nonneg hR_le_R0 fun _ _ => by dsimp [polyHi]; positivity
    have h3 := intervalIntegral.integral_add_adjacent_intervals hi_xR_poly hi_RR0_poly
    linarith
  have hpoly_val : (∫ t in x..R0, polyHi t) = R * δ / 6 := by
    let F : ℝ → ℝ := fun t => -(R * (δ - (t - x) / R) ^ 3 / (6 * δ ^ 2))
    have hd : ∀ t ∈ Set.uIcc x R0, HasDerivAt F (polyHi t) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => δ - (s - x) / R) (-(R⁻¹)) t := by
        simpa using (((hasDerivAt_id t).sub_const x).div_const R).const_sub δ
      have hp3 := hlin.pow 3
      refine ((hp3.const_mul R).div_const (6 * δ ^ 2)).neg.congr_deriv ?_
      dsimp [polyHi]
      field_simp [hRpos.ne', hδ0.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_poly]
    dsimp [F, R0]
    field_simp [hRpos.ne', hδ0.ne']
    ring
  linarith

private lemma log_le_000185_sqrt {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    Real.log x ≤ 0.00185 * Real.sqrt x := by
  let y : ℝ := x / (10 : ℝ) ^ (8 : ℕ)
  have hy1 : 1 ≤ y := by dsimp [y]; rw [le_div_iff₀ (by norm_num)]; linarith [hx]
  have hy0 : 0 < y := by positivity
  have hlog_y : Real.log y ≤ 4 * (y ^ (1 / 4 : ℝ) - 1) := by
    have h4 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ))
    rw [Real.log_rpow hy0] at h4; linarith [h4]
  have hy4_1 : 1 ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
  have hlog10_8 : Real.log ((10 : ℝ) ^ (8 : ℕ)) < 18.48 := by
    rw [Real.log_pow]
    have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; linarith [Real.log_two_lt_d9, log_five_lt, hl10]
  have hx_eq : x = (10 : ℝ) ^ (8 : ℕ) * y := by dsimp [y]; ring
  have hlogx_le : Real.log x ≤ 18.48 * y ^ (1 / 4 : ℝ) := by
    rw [hx_eq, Real.log_mul (by norm_num) hy0.ne']
    nlinarith [hlog_y, hlog10_8, hy4_1]
  have hy_le_sq : y ^ (1 / 4 : ℝ) ≤ Real.sqrt y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hsqx_eq : Real.sqrt x = 10000 * Real.sqrt y := by
    rw [hx_eq, Real.sqrt_mul (by norm_num),
      (show Real.sqrt ((10 : ℝ) ^ (8 : ℕ)) = 10000 by
        rw [show (10 : ℝ) ^ (8 : ℕ) = (10000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])]
  calc Real.log x ≤ 18.48 * y ^ (1 / 4 : ℝ) := hlogx_le
    _ ≤ 18.48 * Real.sqrt y := by nlinarith [hy_le_sq]
    _ = 0.001848 * Real.sqrt x := by rw [hsqx_eq]; ring
    _ ≤ 0.00185 * Real.sqrt x := by linarith [Real.sqrt_nonneg x]

private lemma unsmoothing_tail_arith {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    let δ : ℝ := 2 / Real.sqrt x
    let R : ℝ := Real.exp δ * x
    (Real.log x + δ) * (10 + (1 / 18 : ℝ) * (x * δ + R * δ)) ≤
      Real.sqrt x * ((2 / 9) * Real.log x + 0.02) := by
  intro δ R
  have hx0 : 0 < x := by linarith
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10000 : (10000 : ℝ) = Real.sqrt ((10 : ℝ) ^ (8 : ℕ)) := by
      rw [show (10 : ℝ) ^ (8 : ℕ) = (10000 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.sqrt_sq (by norm_num)]
    rw [h10000]
    exact Real.sqrt_le_sqrt hx
  have hsqx0 : 0 < Real.sqrt x := by linarith
  have hδ0 : 0 < δ := div_pos (by norm_num) hsqx0
  have hδ_le : δ ≤ 0.0002 := by
    dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith [hsqx_ge]
  have hxd : x * δ = 2 * Real.sqrt x := by
    dsimp [δ]; field_simp [hsqx0.ne']; rw [Real.sq_sqrt hx0.le]
  have hexp_12d : Real.exp δ ≤ 1 + 2 * δ := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    have h1p : 0 < 1 - δ := by linarith [hδ_le]
    have h2 : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [Real.exp_neg] at h1
      rw [inv_eq_one_div, le_div_iff₀ h1p]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
      rwa [mul_inv_cancel₀ (Real.exp_pos δ).ne'] at hmul
    refine h2.trans ?_
    rw [inv_le_iff_one_le_mul₀ h1p]
    nlinarith [sq_nonneg δ, hδ0, hδ_le]
  have hRd : R * δ ≤ 2 * Real.sqrt x + 8 := by
    dsimp [R]
    rw [mul_assoc]
    have h1 : Real.exp δ * (x * δ) ≤ (1 + 2 * δ) * (2 * Real.sqrt x) := by
      rw [hxd]
      exact mul_le_mul_of_nonneg_right hexp_12d (by positivity)
    have h2 : (1 + 2 * δ) * (2 * Real.sqrt x) = 2 * Real.sqrt x + 4 * (δ * Real.sqrt x) := by ring
    have h3 : δ * Real.sqrt x = 2 := by dsimp [δ]; field_simp [hsqx0.ne']
    linarith [h1, h2, h3]
  have hlogx_bd : Real.log x ≤ 0.00185 * Real.sqrt x := log_le_000185_sqrt hx
  have hδ_err : δ * (10 + (1 / 18 : ℝ) * (x * δ + R * δ)) ≤ 0.0005 * Real.sqrt x := by
    have h1 : x * δ + R * δ ≤ 4 * Real.sqrt x + 8 := by linarith [hxd, hRd]
    have h2 : δ * (10 + (1 / 18 : ℝ) * (x * δ + R * δ)) ≤
        0.0002 * (10 + (1 / 18 : ℝ) * (4 * Real.sqrt x + 8)) := by
      have hnn : 0 ≤ 10 + (1 / 18 : ℝ) * (x * δ + R * δ) := by positivity
      exact mul_le_mul hδ_le (by linarith [h1]) hnn (by norm_num)
    linarith [hsqx_ge, h2]
  have hlx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith [hx])
  calc (Real.log x + δ) * (10 + (1 / 18 : ℝ) * (x * δ + R * δ))
      = Real.log x * ((1 / 18 : ℝ) * (x * δ + R * δ)) + 10 * Real.log x +
          δ * (10 + (1 / 18 : ℝ) * (x * δ + R * δ)) := by ring
    _ ≤ Real.log x * ((1 / 18 : ℝ) * (4 * Real.sqrt x + 8)) + 10 * Real.log x + 0.0005 * Real.sqrt x := by
          have h1 : (1 / 18 : ℝ) * (x * δ + R * δ) ≤ (1 / 18 : ℝ) * (4 * Real.sqrt x + 8) := by linarith [hxd, hRd]
          have h2 : Real.log x * ((1 / 18 : ℝ) * (x * δ + R * δ)) ≤ Real.log x * ((1 / 18 : ℝ) * (4 * Real.sqrt x + 8)) :=
            mul_le_mul_of_nonneg_left h1 hlx_nn
          linarith [h2, hδ_err]
    _ = Real.sqrt x * ((2 / 9) * Real.log x) + (10 + 4 / 9 : ℝ) * Real.log x + 0.0005 * Real.sqrt x := by ring
    _ ≤ Real.sqrt x * ((2 / 9) * Real.log x + 0.02) := by
          have h3 : (10 + 4 / 9 : ℝ) * Real.log x ≤ (10 + 4 / 9 : ℝ) * (0.00185 * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left hlogx_bd (by norm_num)
          linarith [h3, hsqx_ge]

private lemma unsmoothing_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    let δ : ℝ := 2 / Real.sqrt x
    ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
     (∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp δ * x⌋₊,
        ((ArithmeticFunction.vonMangoldt n * windowPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ n)‖ ≤
      Real.sqrt x * ((2 / 9) * Real.log x + 0.02) := by
  intro δ
  classical
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hexp_ge : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le
  have hexp_le : Real.exp δ ≤ 1.0003 := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
    have h1p : 0 < 1 - δ := by linarith
    have h2 : Real.exp δ ≤ (1 - δ)⁻¹ := by
      rw [Real.exp_neg] at h1
      rw [inv_eq_one_div, le_div_iff₀ h1p]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
      rwa [mul_inv_cancel₀ (Real.exp_pos δ).ne'] at hmul
    refine h2.trans ?_
    rw [inv_le_iff_one_le_mul₀ h1p]
    nlinarith [sq_nonneg δ]
  have hR_ge : x ≤ Real.exp δ * x := by nlinarith
  have hfl_le : ⌊x⌋₊ ≤ ⌊Real.exp δ * x⌋₊ := Nat.floor_mono hR_ge
  let L : ℝ := x * Real.exp (-δ)
  let R : ℝ := Real.exp δ * x
  have hL0 : 0 < L := by positivity
  have hLx : L ≤ x := by
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have h2L : R < 2 * L := by
    dsimp [L, R]
    have h2d : Real.exp (2 * δ) < 2 := by
      have hexp2 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]; nlinarith
    have hmul : Real.exp δ = Real.exp (2 * δ) * Real.exp (-δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; nlinarith [Real.exp_pos (-δ)]
  -- Rewrite difference as sum over (L, x] and (x, R]
  have hsub_Icc : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊R⌋₊ := Finset.Icc_subset_Icc_right hfl_le
  have hsdiff_eq : Finset.Icc 1 ⌊R⌋₊ \ Finset.Icc 1 ⌊x⌋₊ = Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊ := by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hdiff_eq :
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊R⌋₊,
        ((ArithmeticFunction.vonMangoldt n * windowPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ n) =
      (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n * (1 - windowPhi δ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) * χ n) -
      (∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊,
        ((ArithmeticFunction.vonMangoldt n * windowPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ n) := by
    rw [← Finset.sum_sdiff hsub_Icc, hsdiff_eq]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    have h1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
          (↑(windowPhi δ (Real.log ((n : ℝ) / x))) : ℂ) * χ ↑n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
          (1 - (↑(windowPhi δ (Real.log ((n : ℝ) / x))) : ℂ)) * χ ↑n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [← h1]; ring
  have hnorm_split :
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
       (∑ n ∈ Finset.Icc (1 : ℕ) ⌊R⌋₊,
          ((ArithmeticFunction.vonMangoldt n * windowPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ n)‖ ≤
      (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n * wLo x δ n) +
      (∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊,
        ArithmeticFunction.vonMangoldt n * wHi x δ n) := by
    rw [hdiff_eq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hzero : ∀ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ¬ (L < (n : ℝ)) →
          ‖((ArithmeticFunction.vonMangoldt n * (1 - windowPhi δ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) * χ n‖ = 0 := by
        intro n hn hnot
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnL : (n : ℝ) ≤ L := le_of_not_gt hnot
        have hlog : Real.log ((n : ℝ) / x) ≤ -δ := by
          rw [Real.log_le_iff_le_exp (div_pos hn0 hx0), div_le_iff₀ hx0]
          nlinarith
        simp [windowPhi, hlog]
      have hfilt : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          ‖((ArithmeticFunction.vonMangoldt n * (1 - windowPhi δ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) * χ n‖) =
          ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ)),
            ‖((ArithmeticFunction.vonMangoldt n * (1 - windowPhi δ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) * χ n‖ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) ⌊x⌋₊) (fun n : ℕ => L < (n : ℝ))]
        rw [Finset.sum_eq_zero (fun n hn => hzero n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2), add_zero]
      refine (norm_sum_le _ _).trans ?_
      rw [hfilt]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := Finset.mem_filter.mp hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hnI.1).1
      have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI.1).2).trans (Nat.floor_le hx0.le)
      have hlog_gt : -δ < Real.log ((n : ℝ) / x) := by
        rw [Real.lt_log_iff_exp_lt (div_pos hn0 hx0), lt_div_iff₀ hx0]
        nlinarith [hnI.2]
      have hlog_le : Real.log ((n : ℝ) / x) ≤ 0 :=
        Real.log_nonpos (div_pos hn0 hx0).le ((div_le_one hx0).mpr hnx)
      have hphi_eq : 1 - windowPhi δ (Real.log ((n : ℝ) / x)) = wLo x δ n := by
        unfold windowPhi wLo
        rw [if_neg (not_le.mpr hlog_gt), if_pos hlog_le, max_eq_right (by linarith)]
        ring
      have hw_nn : 0 ≤ wLo x δ n := by unfold wLo; positivity
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hphi_eq]; exact mul_nonneg hΛ_nn hw_nn), hphi_eq]
      exact mul_le_of_le_one_right (mul_nonneg hΛ_nn hw_nn) (χ.norm_le_one _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hnI := Finset.mem_Icc.mp hn
      have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt hnI.1
      have hlog_pos : 0 < Real.log ((n : ℝ) / x) :=
        Real.log_pos ((one_lt_div hx0).mpr hnx)
      have hphi_eq : windowPhi δ (Real.log ((n : ℝ) / x)) = wHi x δ n := by
        unfold windowPhi wHi
        rw [if_neg (by linarith), if_neg (not_le.mpr hlog_pos)]
        split_ifs with hlt
        · rw [max_eq_right (by linarith)]
        · rw [max_eq_left (by linarith)]; ring
      have hw_nn : 0 ≤ wHi x δ n := by unfold wHi; positivity
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hphi_eq]; exact mul_nonneg hΛ_nn hw_nn), hphi_eq]
      exact mul_le_of_le_one_right (mul_nonneg hΛ_nn hw_nn) (χ.norm_le_one _)
  -- Next: replace Λ(n) ≤ log R = log x + δ and split by prime_power_mod6, bound integrals
  have hΛ_le : ∀ n ∈ Finset.Icc 1 ⌊R⌋₊, ArithmeticFunction.vonMangoldt n ≤ Real.log x + δ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnR : (n : ℝ) ≤ R := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log R := Real.log_le_log (by exact_mod_cast hn1) hnR
      _ = Real.log x + δ := by dsimp [R]; rw [Real.log_mul (Real.exp_pos δ).ne' hx0.ne', Real.log_exp]; ring
  have hwLo_le_1 : ∀ t : ℝ, L ≤ t → t ≤ x + 12 → wLo x δ t ≤ 1 := by
    intro t _ ht
    unfold wLo
    have hlog : Real.log (t / x) ≤ 12 / x := by
      have ht0 : 0 < t := by
        have hL1 : 1 ≤ L := by
          have : 1 / 2 ≤ Real.exp (-δ) := by
            have := Real.add_one_le_exp (-δ); linarith
          dsimp [L]; nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
        linarith
      calc Real.log (t / x) ≤ t / x - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hx0)
        _ ≤ (x + 12) / x - 1 := by gcongr
        _ = 12 / x := by field_simp [hx0.ne']; ring
    have h12 : 12 / x ≤ 0.01 * δ := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hsqx0]
      nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx, hsqx_ge, Real.mul_self_sqrt hx0.le]
    have hmax : max 0 (Real.log (t / x) + δ) ≤ 1.01 * δ := by
      refine max_le (by positivity) (by linarith)
    rw [div_le_one (by positivity)]
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    nlinarith [sq_nonneg δ]
  have hwHi_le_1 : ∀ t : ℝ, x - 6 ≤ t → t ≤ R + 6 → wHi x δ t ≤ 1 := by
    intro t ht _
    unfold wHi
    have hx6 : 0 < x - 6 := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    have ht0 : 0 < t := hx6.trans_le ht
    have hlog : -(12 / x) ≤ Real.log (t / x) := by
      have h1 : Real.log (x / t) ≤ x / t - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 ht0)
      have h2 : Real.log (x / t) = -Real.log (t / x) := by
        rw [Real.log_div hx0.ne' ht0.ne', Real.log_div ht0.ne' hx0.ne']; ring
      have h3 : x / t - 1 ≤ 6 / (x - 6) := by
        rw [sub_le_iff_le_add, div_le_iff₀ ht0]
        nlinarith [div_mul_cancel₀ (6 : ℝ) hx6.ne']
      have h4 : 6 / (x - 6) ≤ 12 / x := by
        rw [div_le_div_iff₀ hx6 hx0]
        linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
      linarith
    have h12 : 12 / x ≤ 0.01 * δ := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ hx0 hsqx0]
      nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx, hsqx_ge, Real.mul_self_sqrt hx0.le]
    have hmax : max 0 (δ - Real.log (t / x)) ≤ 1.01 * δ := by
      refine max_le (by positivity) (by linarith)
    rw [div_le_one (by positivity)]
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
    nlinarith [sq_nonneg δ]
  -- Integrate `wLo` on `[L, x]` and `wHi` on `[x, R]`
  have hwLo_cont : ContinuousOn (wLo x δ) (Icc L (x + 12)) := by
    unfold wLo
    refine (ContinuousOn.pow ((continuous_const.max continuous_id).comp_continuousOn ?_) 2).div_const _
    refine (ContinuousOn.log (continuousOn_id.div_const x) fun t ht => ?_).add continuousOn_const
    exact div_ne_zero (hL0.trans_le ht.1).ne' hx0.ne'
  have hwLo_mono : ∀ ⦃u v : ℝ⦄, L ≤ u → u ≤ v → v ≤ x + 12 → wLo x δ u ≤ wLo x δ v := by
    intro u v hu huv _
    unfold wLo
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) ?_ 2) (by positivity)
    exact max_le_max_left 0 (add_le_add_left (Real.log_le_log (div_pos (hL0.trans_le hu) hx0)
      (div_le_div_of_nonneg_right huv hx0.le)) δ)
  have hwHi_cont : ContinuousOn (wHi x δ) (Icc (x - 6) (R + 6)) := by
    unfold wHi
    have hx6 : 0 < x - 6 := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    refine (ContinuousOn.pow ((continuous_const.max continuous_id).comp_continuousOn ?_) 2).div_const _
    refine continuousOn_const.sub (ContinuousOn.log (continuousOn_id.div_const x) fun t ht => ?_)
    exact div_ne_zero (hx6.trans_le ht.1).ne' hx0.ne'
  have hwHi_anti : ∀ ⦃u v : ℝ⦄, x - 6 ≤ u → u ≤ v → v ≤ R + 6 → wHi x δ v ≤ wHi x δ u := by
    intro u v hu huv _
    have hx6 : 0 < x - 6 := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    unfold wHi
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left 0 _) ?_ 2) (by positivity)
    exact max_le_max_left 0 (sub_le_sub_left (Real.log_le_log (div_pos (hx6.trans_le hu) hx0)
      (div_le_div_of_nonneg_right huv hx0.le)) δ)
  have hint_wLo : (∫ t in L..(x + 12), wLo x δ t) ≤ x * δ / 6 + 12 := wLo_integral_bd hx
  have hint_wHi : (∫ t in (x - 6)..(R + 6), wHi x δ t) ≤ R * δ / 6 + 6 := wHi_integral_bd hx
  -- Now bound S_lo + S_hi by splitting prime powers
  have hSlo_bd : (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ)),
      ArithmeticFunction.vonMangoldt n * wLo x δ n) ≤
      (Real.log x + δ) * (2 + (1 / 3 : ℝ) * (x * δ / 6 + 12)) := by
    let Slo := (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ))
    have h1 : (∑ n ∈ Slo, ArithmeticFunction.vonMangoldt n * wLo x δ n) ≤
        (Real.log x + δ) * ∑ n ∈ Slo.filter (fun n : ℕ => IsPrimePow n), wLo x δ n := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Slo (fun n => IsPrimePow n)]
      have hz : ∑ n ∈ Slo.filter (fun n => ¬ IsPrimePow n), ArithmeticFunction.vonMangoldt n * wLo x δ n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hΛ := hΛ_le n (hsub_Icc hnI.1)
      have hw_nn : 0 ≤ wLo x δ n := by unfold wLo; positivity
      exact mul_le_mul_of_nonneg_right hΛ hw_nn
    have hlogx_nn : 0 ≤ Real.log x + δ := by
      have : (1 : ℝ) ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
      linarith [Real.log_nonneg this]
    have hsplit_pp :
        (∑ n ∈ Slo.filter (fun n => IsPrimePow n), wLo x δ n) ≤
        (∑ n ∈ Slo.filter (fun n => Nat.mod n 6 = 1), wLo x δ n) +
        (∑ n ∈ Slo.filter (fun n => Nat.mod n 6 = 5), wLo x δ n) +
        (∑ n ∈ Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k), wLo x δ n) +
        (∑ n ∈ Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wLo x δ n) := by
      have hsub : Slo.filter (fun n => IsPrimePow n) ⊆
          Slo.filter (fun n => Nat.mod n 6 = 1) ∪ Slo.filter (fun n => Nat.mod n 6 = 5) ∪
          Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ∪ Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases prime_power_mod6 hn.2 with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hn.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hn.1, h⟩))
        · exact Or.inl (Or.inr ⟨hn.1, h⟩)
        · exact Or.inr ⟨hn.1, h⟩
      have hw_nn : ∀ n, 0 ≤ wLo x δ n := fun n => by unfold wLo; positivity
      calc ∑ n ∈ Slo.filter (fun n => IsPrimePow n), wLo x δ n
          ≤ ∑ n ∈ Slo.filter (fun n => Nat.mod n 6 = 1) ∪ Slo.filter (fun n => Nat.mod n 6 = 5) ∪
              Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ∪ Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wLo x δ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _
        _ ≤ _ := by
            have u1 := sum_union_le_add (Slo.filter (fun n => Nat.mod n 6 = 1) ∪ Slo.filter (fun n => Nat.mod n 6 = 5) ∪
              Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k)) (Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k))
              (fun n => wLo x δ n) (fun _ _ => hw_nn _)
            have u2 := sum_union_le_add (Slo.filter (fun n => Nat.mod n 6 = 1) ∪ Slo.filter (fun n => Nat.mod n 6 = 5))
              (Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k)) (fun n => wLo x δ n) (fun _ _ => hw_nn _)
            have u3 := sum_union_le_add (Slo.filter (fun n => Nat.mod n 6 = 1))
              (Slo.filter (fun n => Nat.mod n 6 = 5)) (fun n => wLo x δ n) (fun _ _ => hw_nn _)
            linarith [u1, u2, u3]
    have hm1 : (∑ n ∈ Slo.filter (fun n => Nat.mod n 6 = 1), wLo x δ n) ≤
        (1 / 6 : ℝ) * ∫ t in L..(x + 12), wLo x δ t := by
      have heq : Slo.filter (fun n => Nat.mod n 6 = 1) =
          (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ Nat.mod n 6 = 1) := by
        ext n; simp only [Slo, Finset.mem_filter, and_assoc]
      rw [heq]
      exact sum_mod6_inc_le_integral (by norm_num) hL0.le hLx (wLo x δ) hwLo_cont hwLo_mono
        fun _ _ => by unfold wLo; positivity
    have hm5 : (∑ n ∈ Slo.filter (fun n => Nat.mod n 6 = 5), wLo x δ n) ≤
        (1 / 6 : ℝ) * ∫ t in L..(x + 12), wLo x δ t := by
      have heq : Slo.filter (fun n => Nat.mod n 6 = 5) =
          (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ Nat.mod n 6 = 5) := by
        ext n; simp only [Slo, Finset.mem_filter, and_assoc]
      rw [heq]
      exact sum_mod6_inc_le_integral (by norm_num) hL0.le hLx (wLo x δ) hwLo_cont hwLo_mono
        fun _ _ => by unfold wLo; positivity
    have h2pow : (∑ n ∈ Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k), wLo x δ n) ≤ 1 := by
      have hsub2 : Slo.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ⊆
          (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = 2 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        have hnI := Finset.mem_filter.mp hn.1
        exact ⟨hnI.1, hnI.2, hn.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by unfold wLo; positivity).trans ?_
      exact sum_pow_in_window_le (b := 2) (by norm_num) (A := 1) le_rfl hL0 (hR_ge.trans_lt h2L)
        (fun n => wLo x δ n) (fun _ => by unfold wLo; positivity) 1 (fun n hn hnL =>
          hwLo_le_1 n hnL.le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
            ((Nat.floor_le hx0.le).trans (by linarith))))
        (by norm_num)
    have h3pow : (∑ n ∈ Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wLo x δ n) ≤ 1 := by
      have hsub3 : Slo.filter (fun n => ∃ k : ℕ, n = 3 ^ k) ⊆
          (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = 3 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        have hnI := Finset.mem_filter.mp hn.1
        exact ⟨hnI.1, hnI.2, hn.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => by unfold wLo; positivity).trans ?_
      exact sum_pow_in_window_le (b := 3) (by norm_num) (A := 1) le_rfl hL0 (hR_ge.trans_lt h2L)
        (fun n => wLo x δ n) (fun _ => by unfold wLo; positivity) 1 (fun n hn hnL =>
          hwLo_le_1 n hnL.le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans
            ((Nat.floor_le hx0.le).trans (by linarith))))
        (by norm_num)
    have htot_w : (∑ n ∈ Slo.filter (fun n => IsPrimePow n), wLo x δ n) ≤ 2 + (1 / 3 : ℝ) * (x * δ / 6 + 12) := by
      linarith [hsplit_pp, hm1, hm5, h2pow, h3pow, hint_wLo]
    exact h1.trans (mul_le_mul_of_nonneg_left htot_w hlogx_nn)
  have hShi_bd : (∑ n ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊, ArithmeticFunction.vonMangoldt n * wHi x δ n) ≤
      (Real.log x + δ) * (2 + (1 / 3 : ℝ) * (R * δ / 6 + 6)) := by
    let Shi := Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊
    have h1 : (∑ n ∈ Shi, ArithmeticFunction.vonMangoldt n * wHi x δ n) ≤
        (Real.log x + δ) * ∑ n ∈ Shi.filter (fun n => IsPrimePow n), wHi x δ n := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Shi (fun n => IsPrimePow n)]
      have hz : ∑ n ∈ Shi.filter (fun n => ¬ IsPrimePow n), ArithmeticFunction.vonMangoldt n * wHi x δ n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := Finset.mem_filter.mp hn
      have hnI1 := Finset.mem_Icc.mp hnI.1
      have hnR : n ∈ Finset.Icc 1 ⌊R⌋₊ := Finset.mem_Icc.mpr ⟨by omega, hnI1.2⟩
      have hΛ := hΛ_le n hnR
      have hw_nn : 0 ≤ wHi x δ n := by unfold wHi; positivity
      exact mul_le_mul_of_nonneg_right hΛ hw_nn
    have hlogx_nn : 0 ≤ Real.log x + δ := by
      have : (1 : ℝ) ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
      linarith [Real.log_nonneg this]
    have hsplit_pp :
        (∑ n ∈ Shi.filter (fun n => IsPrimePow n), wHi x δ n) ≤
        (∑ n ∈ Shi.filter (fun n => Nat.mod n 6 = 1), wHi x δ n) +
        (∑ n ∈ Shi.filter (fun n => Nat.mod n 6 = 5), wHi x δ n) +
        (∑ n ∈ Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k), wHi x δ n) +
        (∑ n ∈ Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wHi x δ n) := by
      have hsub : Shi.filter (fun n => IsPrimePow n) ⊆
          Shi.filter (fun n => Nat.mod n 6 = 1) ∪ Shi.filter (fun n => Nat.mod n 6 = 5) ∪
          Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ∪ Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn
        simp only [Finset.mem_union, Finset.mem_filter]
        rcases prime_power_mod6 hn.2 with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hn.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hn.1, h⟩))
        · exact Or.inl (Or.inr ⟨hn.1, h⟩)
        · exact Or.inr ⟨hn.1, h⟩
      have hw_nn : ∀ n, 0 ≤ wHi x δ n := fun n => by unfold wHi; positivity
      calc ∑ n ∈ Shi.filter (fun n => IsPrimePow n), wHi x δ n
          ≤ ∑ n ∈ Shi.filter (fun n => Nat.mod n 6 = 1) ∪ Shi.filter (fun n => Nat.mod n 6 = 5) ∪
              Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ∪ Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wHi x δ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw_nn _
        _ ≤ _ := by
            have u1 := sum_union_le_add (Shi.filter (fun n => Nat.mod n 6 = 1) ∪ Shi.filter (fun n => Nat.mod n 6 = 5) ∪
              Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k)) (Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k))
              (fun n => wHi x δ n) (fun _ _ => hw_nn _)
            have u2 := sum_union_le_add (Shi.filter (fun n => Nat.mod n 6 = 1) ∪ Shi.filter (fun n => Nat.mod n 6 = 5))
              (Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k)) (fun n => wHi x δ n) (fun _ _ => hw_nn _)
            have u3 := sum_union_le_add (Shi.filter (fun n => Nat.mod n 6 = 1))
              (Shi.filter (fun n => Nat.mod n 6 = 5)) (fun n => wHi x δ n) (fun _ _ => hw_nn _)
            linarith [u1, u2, u3]
    have hm1 : (∑ n ∈ Shi.filter (fun n => Nat.mod n 6 = 1), wHi x δ n) ≤
        (1 / 6 : ℝ) * ∫ t in (x - 6)..(R + 6), wHi x δ t :=
      sum_mod6_dec_le_integral (by norm_num) (by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx])
        hR_ge (wHi x δ) hwHi_cont hwHi_anti fun _ _ => by unfold wHi; positivity
    have hm5 : (∑ n ∈ Shi.filter (fun n => Nat.mod n 6 = 5), wHi x δ n) ≤
        (1 / 6 : ℝ) * ∫ t in (x - 6)..(R + 6), wHi x δ t :=
      sum_mod6_dec_le_integral (by norm_num) (by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx])
        hR_ge (wHi x δ) hwHi_cont hwHi_anti fun _ _ => by unfold wHi; positivity
    have h2pow : (∑ n ∈ Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k), wHi x δ n) ≤ 1 := by
      have hsub2 : Shi.filter (fun n => ∃ k : ℕ, n = 2 ^ k) ⊆
          (Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = 2 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Icc.mp hn.1).1
        exact ⟨hn.1, hLx.trans_lt hnx, hn.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by unfold wHi; positivity).trans ?_
      exact sum_pow_in_window_le (b := 2) (by norm_num) (A := ⌊x⌋₊ + 1) (by omega) hL0 h2L (fun n => wHi x δ n)
        (fun _ => by unfold wHi; positivity) 1 (fun n hn _ => by
          have hnI := Finset.mem_Icc.mp hn
          have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt hnI.1
          exact hwHi_le_1 n (by linarith)
            ((Nat.cast_le.mpr hnI.2).trans ((Nat.floor_le (by positivity)).trans (by linarith))))
        (by norm_num)
    have h3pow : (∑ n ∈ Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k), wHi x δ n) ≤ 1 := by
      have hsub3 : Shi.filter (fun n => ∃ k : ℕ, n = 3 ^ k) ⊆
          (Finset.Icc (⌊x⌋₊ + 1) ⌊R⌋₊).filter (fun n : ℕ => L < (n : ℝ) ∧ ∃ k : ℕ, n = 3 ^ k) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Icc.mp hn.1).1
        exact ⟨hn.1, hLx.trans_lt hnx, hn.2⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ => by unfold wHi; positivity).trans ?_
      exact sum_pow_in_window_le (b := 3) (by norm_num) (A := ⌊x⌋₊ + 1) (by omega) hL0 h2L (fun n => wHi x δ n)
        (fun _ => by unfold wHi; positivity) 1 (fun n hn _ => by
          have hnI := Finset.mem_Icc.mp hn
          have hnx : x < (n : ℝ) := Nat.lt_of_floor_lt hnI.1
          exact hwHi_le_1 n (by linarith)
            ((Nat.cast_le.mpr hnI.2).trans ((Nat.floor_le (by positivity)).trans (by linarith))))
        (by norm_num)
    have htot_w : (∑ n ∈ Shi.filter (fun n => IsPrimePow n), wHi x δ n) ≤ 2 + (1 / 3 : ℝ) * (R * δ / 6 + 6) := by
      linarith [hsplit_pp, hm1, hm5, h2pow, h3pow, hint_wHi]
    exact h1.trans (mul_le_mul_of_nonneg_left htot_w hlogx_nn)
  have htot := hnorm_split.trans (add_le_add hSlo_bd hShi_bd)
  have hsum_eq :
      (Real.log x + δ) * (2 + (1 / 3 : ℝ) * (x * δ / 6 + 12)) +
        (Real.log x + δ) * (2 + (1 / 3 : ℝ) * (R * δ / 6 + 6)) =
      (Real.log x + δ) * (10 + (1 / 18 : ℝ) * (x * δ + R * δ)) := by ring
  exact (htot.trans_eq hsum_eq).trans (unsmoothing_tail_arith hx)

private lemma cut_final_numeric_bounds {x : ℝ} {q : ℕ}
    (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hq : 3 ≤ q) (hqx : (q : ℝ) < Real.sqrt x) :
    let δ : ℝ := 2 / Real.sqrt x
    let T : ℝ := x ^ 2
    (18.018 : ℝ) ≤ Real.log x ∧
    Real.log (q : ℝ) ≤ (1 / 2) * Real.log x ∧
    32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤
      0.01 * Real.sqrt x ∧
    16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 ≤ 2.8 * Real.sqrt x := by
  intro δ T
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hx2 : 2 ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hlogx_lo : (18.018 : ℝ) ≤ Real.log x := by
    have h26 : (2 : ℝ) ^ (26 : ℕ) ≤ x := by
      have : (2 : ℝ) ^ (26 : ℕ) ≤ (10 : ℝ) ^ (8 : ℕ) := by norm_num
      exact this.trans hx
    have := Real.log_le_log (by positivity) h26
    rw [Real.log_pow] at this
    push_cast at this
    linarith [Real.log_two_gt_d9]
  have hlogq_hi : Real.log (q : ℝ) ≤ (1 / 2) * Real.log x := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlg := Real.log_le_log hq0 hqx.le
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hx0] at hlg
  have hlogx_sq : Real.log x ^ 2 ≤ 0.0345 * Real.sqrt x := by
    let y : ℝ := x / (10 : ℝ) ^ (8 : ℕ)
    have hy1 : 1 ≤ y := by dsimp [y]; rw [le_div_iff₀ (by norm_num)]; linarith
    have hy0 : 0 < y := by positivity
    have hy4_1 : 1 ≤ y ^ (1 / 4 : ℝ) := Real.one_le_rpow hy1 (by norm_num)
    have hlog_y : Real.log y ≤ 4 * (y ^ (1 / 4 : ℝ) - 1) := by
      have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 (1 / 4 : ℝ))
      rw [Real.log_rpow hy0] at h4; linarith
    have hlog10_8 : Real.log ((10 : ℝ) ^ (8 : ℕ)) < 18.48 := by
      rw [Real.log_pow]
      have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9, log_five_lt]
    have hx_eq : x = (10 : ℝ) ^ (8 : ℕ) * y := by dsimp [y]; ring
    have hlogx_le : Real.log x ≤ 18.48 * y ^ (1 / 4 : ℝ) := by
      rw [hx_eq, Real.log_mul (by norm_num) hy0.ne']; nlinarith
    have hy_sq : (y ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]; norm_num
    have hsqx_eq : Real.sqrt x = 10000 * Real.sqrt y := by
      rw [hx_eq, Real.sqrt_mul (by norm_num),
        (show Real.sqrt ((10 : ℝ) ^ (8 : ℕ)) = 10000 by
          rw [show (10 : ℝ) ^ (8 : ℕ) = (10000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])]
    have hlx_nn : 0 ≤ Real.log x := by linarith [hlogx_lo]
    calc Real.log x ^ 2 ≤ (18.48 * y ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlx_nn hlogx_le 2
      _ = 341.5104 * Real.sqrt y := by rw [mul_pow, hy_sq]; norm_num
      _ ≤ 345 * Real.sqrt y := by nlinarith [Real.sqrt_nonneg y]
      _ = 0.0345 * Real.sqrt x := by rw [hsqx_eq]; ring
  have hlogx_le_x : Real.log x ≤ 4 * x := by
    have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
    rw [Real.log_rpow hx0] at h4
    have hx4 : x ^ (1 / 4 : ℝ) ≤ x := by
      calc x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hx2]) (by norm_num)
        _ = x := Real.rpow_one x
    linarith [h4, hx4]
  have he1_bd : 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤
      0.01 * Real.sqrt x := by
    have hδT : δ ^ 2 * T ^ 2 = 4 * x ^ 3 := by
      dsimp [δ, T]; rw [div_pow]; field_simp [hx0.ne']; rw [Real.sq_sqrt hx0.le]; ring
    have hexp2 : Real.exp (δ / 2) ≤ 2 := by
      have h1 : 1 - δ / 2 ≤ Real.exp (-(δ / 2)) := by have := Real.add_one_le_exp (-(δ / 2)); linarith
      have h1p : 0 < 1 - δ / 2 := by linarith [hδ_le]
      have h2 : Real.exp (δ / 2) ≤ (1 - δ / 2)⁻¹ := by
        rw [Real.exp_neg] at h1
        rw [inv_eq_one_div, le_div_iff₀ h1p]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ / 2)).le
        rwa [mul_inv_cancel₀ (Real.exp_pos (δ / 2)).ne'] at hmul
      refine h2.trans ?_
      rw [inv_le_iff_one_le_mul₀ h1p]; nlinarith [hδ0, hδ_le]
    have hqt_le : (q : ℝ) * T ≤ x ^ 3 := by
      have hq_le_x : (q : ℝ) ≤ x := by
        have : Real.sqrt x ≤ x := by nlinarith [Real.sq_sqrt hx0.le, hsqx0.le, hx2]
        linarith [hqx, this]
      dsimp [T]; nlinarith [sq_nonneg x, hx0]
    have hlog_qt : Real.log ((q : ℝ) * T) + 6 ≤ 14 * x := by
      have h1 : Real.log ((q : ℝ) * T) ≤ 3 * Real.log x := by
        calc Real.log ((q : ℝ) * T) ≤ Real.log (x ^ 3) := Real.log_le_log (by positivity) hqt_le
          _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
      linarith [h1, hlogx_le_x, show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    rw [hδT, div_le_iff₀ (by positivity)]
    have hnum : 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) ≤
        32 * Real.sqrt x * 2 * (14 * x) := by
      have hnn : 0 ≤ Real.log ((q : ℝ) * T) + 6 := by
        have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
        have hqt1 : 1 ≤ (q : ℝ) * T := by dsimp [T]; nlinarith [hx2]
        linarith [Real.log_nonneg hqt1]
      gcongr
    have hx_bd : 32 * Real.sqrt x * 2 * (14 * x) ≤ 0.01 * Real.sqrt x * (4 * x ^ 3) := by
      have hx2_le : 896 ≤ 0.04 * x ^ 2 := by nlinarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
      calc 32 * Real.sqrt x * 2 * (14 * x) = Real.sqrt x * x * 896 := by ring
        _ ≤ Real.sqrt x * x * (0.04 * x ^ 2) := mul_le_mul_of_nonneg_left hx2_le (by positivity)
        _ = 0.01 * Real.sqrt x * (4 * x ^ 3) := by ring
    linarith [hnum, hx_bd]
  have he2_bd : 16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 ≤ 2.8 * Real.sqrt x := by
    have hqxd : (q : ℝ) * x / δ ≤ x ^ 2 := by
      have hd_eq : (q : ℝ) * x / δ = (q : ℝ) * x * Real.sqrt x / 2 := by
        dsimp [δ]; field_simp [hsqx0.ne']
      rw [hd_eq]
      have hmul : (q : ℝ) * Real.sqrt x ≤ x := by
        have := mul_le_mul_of_nonneg_right hqx.le hsqx0.le
        rwa [Real.mul_self_sqrt hx0.le] at this
      have hmul2 : (q : ℝ) * x * Real.sqrt x ≤ x ^ 2 := by
        calc (q : ℝ) * x * Real.sqrt x = x * ((q : ℝ) * Real.sqrt x) := by ring
          _ ≤ x * x := mul_le_mul_of_nonneg_left hmul hx0.le
          _ = x ^ 2 := by ring
      linarith [hmul2, sq_nonneg x]
    have hlog_qxd : Real.log ((q : ℝ) * x / δ) ≤ 2 * Real.log x := by
      have hqxd0 : 0 < (q : ℝ) * x / δ := by
        have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        positivity
      calc Real.log ((q : ℝ) * x / δ) ≤ Real.log (x ^ 2) := Real.log_le_log hqxd0 hqxd
        _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
    have hsum_le : Real.log ((q : ℝ) * x / δ) + 4 ≤ 2.23 * Real.log x := by linarith [hlog_qxd, hlogx_lo]
    have hsum_nn : 0 ≤ Real.log ((q : ℝ) * x / δ) + 4 := by
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      have hge1 : 1 ≤ (q : ℝ) * x / δ := by
        rw [le_div_iff₀ hδ0]
        have hqx_ge : 6 ≤ (q : ℝ) * x := by nlinarith [hq3, hx2]
        linarith [hqx_ge, hδ_le]
      linarith [Real.log_nonneg hge1]
    calc 16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2
        ≤ 16 * (2.23 * Real.log x) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le 2) (by norm_num)
      _ = 79.5664 * Real.log x ^ 2 := by ring
      _ ≤ 79.5664 * (0.0345 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlogx_sq (by norm_num)
      _ ≤ 2.8 * Real.sqrt x := by linarith [hsqx0]
  exact ⟨hlogx_lo, hlogq_hi, he1_bd, he2_bd⟩

end Conjectures.Cuts.Task702cd4b33528850db52a665a_aux

section
open Conjectures.Cuts.Task702cd4b33528850db52a665a_aux
open scoped BigOperators

private theorem prim_char_bound :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3), (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive → x5 ≠ (1 : DirichletCharacter ℂ x3) → ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x11) * x5 ↑x11‖ ≤ √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3) := by
  intro hGRH x q _ χ hx hq hqx hχ hχ1
  let δ : ℝ := 2 / Real.sqrt x
  let T : ℝ := x ^ 2
  have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hsqx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 0.0002 := by dsimp [δ]; rw [div_le_iff₀ hsqx0]; linarith
  have hδ_half : δ ≤ 1 / 2 := by linarith
  have hx2 : 2 ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hT2 : 2 ≤ T := by dsimp [T]; nlinarith
  have hq2 : 2 ≤ q := by omega
  obtain ⟨Z, hZ, hexp_bd⟩ := Conjectures.Goldbach.GmSmoothedExplicitFormula hGRH q χ hq2 hχ
    x δ T hx2 hδ0 hδ_half hT2
  have hzero_bd := zero_sum_explicit_bound hGRH hq hχ hχ1 hx hqx Z hZ
  have hunsmooth_bd := unsmoothing_bound χ hx
  have hnum := cut_final_numeric_bounds hx hq hqx
  dsimp only at hexp_bd hzero_bd hunsmooth_bd hnum
  rcases hnum with ⟨hlogx_lo, hlogq_hi, he1_bd, he2_bd⟩
  -- Triangle inequality: `S = (S - S_Φ) + (S_Φ + S_Z) - S_Z`
  let Φfn : ℝ → ℝ := fun w => if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
    else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0
  have hΦ_eq : Φfn = windowPhi δ := rfl
  let S : ℂ := ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(ArithmeticFunction.vonMangoldt n) * χ ↑n
  let SΦ : ℂ := ∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp δ * x⌋₊,
    ((ArithmeticFunction.vonMangoldt n * Φfn (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ ↑n
  let SZ : ℂ := ∑ ρ ∈ Z, ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℂ) *
    (x : ℂ) ^ ρ * (((Complex.exp (((δ / 2 : ℝ) : ℂ) * ρ) -
      Complex.exp (((-(δ / 2) : ℝ) : ℂ) * ρ)) / ((δ : ℂ) * ρ)) ^ 2) / ρ
  have htri : ‖S‖ ≤ ‖S - SΦ‖ + ‖SΦ + SZ‖ + ‖SZ‖ := by
    have heq : S = (S - SΦ) + (SΦ + SZ) - SZ := by ring
    conv_lhs => rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 : ‖SΦ + SZ‖ ≤ 2.81 * Real.sqrt x := by
    have hexp_bd' : ‖SΦ + SZ‖ ≤ 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) +
        16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 := hexp_bd
    have he1' : 32 * Real.sqrt x * Real.exp (δ / 2) * (Real.log ((q : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤
        0.01 * Real.sqrt x := he1_bd
    have he2' : 16 * (Real.log ((q : ℝ) * x / δ) + 4) ^ 2 ≤ 2.8 * Real.sqrt x := he2_bd
    linarith [hexp_bd', he1', he2']
  have hunsmooth_bd' : ‖S - SΦ‖ ≤ Real.sqrt x * ((2 / 9) * Real.log x + 0.02) := by
    rw [show SΦ = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊Real.exp δ * x⌋₊,
      ((ArithmeticFunction.vonMangoldt n * windowPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ ↑n from rfl]
    exact hunsmooth_bd
  have hzero_bd' : ‖SZ‖ ≤ Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) +
      Real.log (q : ℝ) * Real.log x / (2 * Real.pi) -
      0.212 * Real.log x + 1.182 * Real.log (q : ℝ) + 2.52) := hzero_bd
  have h2 : ‖S‖ ≤
      Real.sqrt x * ((2 / 9) * Real.log x + 0.02) + 2.81 * Real.sqrt x +
      Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log x / (2 * Real.pi) -
        0.212 * Real.log x + 1.182 * Real.log (q : ℝ) + 2.52) := by
    exact htri.trans (add_le_add (add_le_add hunsmooth_bd' h1) hzero_bd')
  have hfac : Real.sqrt x * ((2 / 9) * Real.log x + 0.02) + 2.81 * Real.sqrt x +
      Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log x / (2 * Real.pi) -
        0.212 * Real.log x + 1.182 * Real.log (q : ℝ) + 2.52) =
      Real.sqrt x * (Real.log x ^ 2 / (8 * Real.pi) +
        Real.log (q : ℝ) * Real.log x / (2 * Real.pi) +
        (2 / 9 - 0.212) * Real.log x + 1.182 * Real.log (q : ℝ) + (0.02 + 2.81 + 2.52)) := by ring
  rw [hfac] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hsqx0.le)
  linarith [hlogx_lo, hlogq_hi]

end



section Task702cd4b33528850db52a665a_ortho

open Complex Real
open scoped BigOperators ArithmeticFunction

private lemma riemannZeta_ne_zero_of_grh
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1
  have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  rwa [DirichletCharacter.LFunction_modOne_eq] at hL

private lemma level_two_eq_one (ψ : DirichletCharacter ℂ 2) : ψ = 1 := by
  ext a
  have ha1 : a = 1 := (by decide : ∀ x : (ZMod 2)ˣ, x = 1) a
  rw [ha1, Units.val_one, map_one, map_one]

private lemma conductor_ge_three_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ1 : χ ≠ 1) : 3 ≤ χ.conductor := by
  have hd0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hd1 : χ.conductor ≠ 1 := (χ.eq_one_iff_conductor_eq_one.not).mp hχ1
  have hd2 : χ.conductor ≠ 2 := by
    intro hd2
    have hprim1 : χ.primitiveCharacter = 1 := by
      have h : ∀ (d : ℕ) (hd : d = 2) (ψ : DirichletCharacter ℂ d), ψ = 1 := by
        intro d hd ψ
        subst hd
        exact level_two_eq_one ψ
      exact h χ.conductor hd2 χ.primitiveCharacter
    have hEq : χ = 1 := by
      rw [← χ.changeLevel_primitiveCharacter, hprim1, DirichletCharacter.changeLevel_one]
    exact hχ1 hEq
  omega

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hsdiff : t a ∪ s.biUnion t = (t a \ s.biUnion t) ∪ s.biUnion t := by
        ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hsdiff, Finset.sum_union Finset.sdiff_disjoint]
      have hsub : ∑ b ∈ t a \ s.biUnion t, f b ≤ ∑ b ∈ t a, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => hf _)
      linarith
    linarith

private lemma conductor_change_sum_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hx0 : 0 < x := by positivity
  have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hterm : ∀ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      ‖(Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
        if IsPrimePow n ∧ ¬ n.Coprime q then Λ n else 0 := by
    intro n _
    by_cases hpp : IsPrimePow n
    · by_cases hcop : n.Coprime q
      · have hcopZ : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
        have heq := χ.primitiveCharacter_apply_of_isCoprime hcopZ
        simp only [Int.cast_natCast] at heq
        rw [heq, sub_self, mul_zero, norm_zero]
        split_ifs
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact le_rfl
      · simp only [hpp, hcop, not_false_eq_true, and_self, ↓reduceIte]
        have hnu : ¬ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).not.mpr hcop
        rw [MulChar.map_nonunit _ hnu, zero_sub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (χ.primitiveCharacter.norm_le_one _)
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, Complex.ofReal_zero, zero_mul,
        norm_zero]
      simp only [hpp, false_and, ↓reduceIte, le_rfl]
  have h1 : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod χ.conductor))‖ ≤
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    rw [Finset.sum_filter]
  have hsub : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image] at hn ⊢
    rcases hn with ⟨⟨_, hn_le⟩, hpp, hncop⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp_ncop : ¬ p.Coprime q := fun hc => hncop (hc.pow_left k)
    have hp_dvd : p ∣ q := hp.dvd_iff_not_coprime.mpr hp_ncop
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩, k, ⟨hk, ?_⟩, rfl⟩
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hn_le
  have h2 : ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n ≤
      ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    exact Finset.sum_le_sum (fun p _ => sum_image_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg))
  have h3 : ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) ≤
      (q.primeFactors.card : ℝ) * Real.log x := by
    calc ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k)
        ≤ ∑ p ∈ q.primeFactors, Real.log x := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          have hterm_k : ∀ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) = Real.log p := by
            intro k hk
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
          rw [Finset.sum_congr rfl hterm_k, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          have hpow_le : (p : ℝ) ^ Nat.log p ⌊x⌋₊ ≤ x := by
            have hnat : p ^ Nat.log p ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self p (by omega)
            have h1' : ((p ^ Nat.log p ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
            push_cast at h1'
            exact h1'.trans (Nat.floor_le hx0.le)
          have hpow_pos : 0 < (p : ℝ) ^ Nat.log p ⌊x⌋₊ := by
            have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
            positivity
          calc (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p
              = Real.log ((p : ℝ) ^ Nat.log p ⌊x⌋₊) := (Real.log_pow (p : ℝ) (Nat.log p ⌊x⌋₊)).symm
            _ ≤ Real.log x := Real.log_le_log hpow_pos hpow_le
      _ = (q.primeFactors.card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    have hpow_le_q : 2 ^ q.primeFactors.card ≤ q := by
      have h1' : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by
        rw [Finset.prod_const]
      have h2' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      have h3' : ∏ p ∈ q.primeFactors, p ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      omega
    have hpow_le_qR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
    exact Real.log_le_log (by positivity) hpow_le_qR
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hcard hlogx_nn)))

private lemma prim_char_mod_bound
    (hprim : ∀ (x2 : ℝ) (x3 : ℕ) [NeZero x3] (x5 : DirichletCharacter ℂ x3),
      (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive →
      x5 ≠ (1 : DirichletCharacter ℂ x3) →
      ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(Λ x11) * x5 ↑x11‖ ≤
        √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    {x : ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) (hq : 3 ≤ q) (hqx : (q : ℝ) < √x) (hχ1 : χ ≠ 1) :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ↑(Λ n) * χ ↑n‖ ≤
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by
  set d := χ.conductor
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_ne0 : d ≠ 0 := χ.conductor_ne_zero
  have : NeZero d := ⟨hd_ne0⟩
  have hd_ge3 : 3 ≤ d := conductor_ge_three_of_ne_one hχ1
  have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) hd_dvd
  by_cases hdq : d = q
  · have hprim_χ : χ.IsPrimitive := χ.isPrimitive_def.mpr hdq
    exact hprim x q χ hx hq hqx hprim_χ hχ1
  · have h2d_le_q : 2 * d ≤ q := by
      rcases hd_dvd with ⟨k, hk⟩
      have hk_ge2 : 2 ≤ k := by
        by_contra hk2
        have hk_le1 : k ≤ 1 := by omega
        rcases eq_or_lt_of_le hk_le1 with rfl | hk0
        · exact hdq (by omega)
        · have : k = 0 := by omega
          subst this; omega
      nlinarith
    have hdx : (d : ℝ) < √x := lt_of_le_of_lt (by exact_mod_cast hd_le_q) hqx
    have hχ0_prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ0_ne1 : χ.primitiveCharacter ≠ 1 := by
      intro h1
      apply hχ1
      rw [← χ.changeLevel_primitiveCharacter, h1, DirichletCharacter.changeLevel_one]
    have hbd0 := hprim x d χ.primitiveCharacter hx hd_ge3 hdx hχ0_prim hχ0_ne1
    have hdiff := conductor_change_sum_le hq χ hx
    have hsplit : ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) =
        (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)) +
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      ring
    have htri : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ +
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (Λ n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d))‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hx0 : 0 < x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hsqx0 : 0 < √x := Real.sqrt_pos.mpr hx0
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlog_d_le : Real.log (d : ℝ) ≤ Real.log (q : ℝ) - Real.log 2 := by
      have h2d_le_qR : 2 * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2d_le_q
      have hlg := Real.log_le_log (by positivity) h2d_le_qR
      rw [Real.log_mul (by norm_num) hd_pos.ne'] at hlg
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hlogd_le_logq : Real.log (d : ℝ) ≤ Real.log (q : ℝ) := by linarith
    have hbd0' : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) -
          √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by
      have hmul1 : Real.log (d : ℝ) * Real.log x / (2 * Real.pi) ≤
          (Real.log (q : ℝ) - Real.log 2) * Real.log x / (2 * Real.pi) := by gcongr
      have hmul2 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * Real.log (q : ℝ) := by gcongr
      have hsub_eq :
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            (Real.log ↑q - Real.log 2) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) =
          √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) -
            √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by ring
      calc ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖
          ≤ √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d) := hbd0
        _ ≤ √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
              (Real.log ↑q - Real.log 2) * Real.log x / ((2 : ℝ) * Real.pi) +
              (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by
            refine mul_le_mul_of_nonneg_left ?_ hsqx0.le
            linarith
        _ = _ := hsub_eq
    have herr_le : Real.log (q : ℝ) / Real.log 2 * Real.log x ≤
        √x * (Real.log 2 / ((2 : ℝ) * Real.pi)) * Real.log x := by
      refine mul_le_mul_of_nonneg_right ?_ hlogx_nn
      have hlogq_half : Real.log (q : ℝ) ≤ (1 / 2 : ℝ) * Real.log x := by
        have hlg := Real.log_le_log hq_pos hqx.le
        rwa [Real.sqrt_eq_rpow, Real.log_rpow hx0] at hlg
      have hlogx_rpow : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h4 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ))
        rw [Real.log_rpow hx0] at h4
        linarith
      have hx4_ge : (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have h100 : (100 : ℝ) = ((10 : ℝ) ^ (8 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [show (10 : ℝ) ^ (8 : ℕ) = (100 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h100]
        exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
      have hsqx_eq : √x = (x ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hx4_sq : 100 * x ^ (1 / 4 : ℝ) ≤ √x := by
        rw [hsqx_eq]
        nlinarith [hx4_ge]
      have hlogq_sqx : Real.log (q : ℝ) ≤ 0.02 * √x := by linarith
      have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hpi_lt : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
      have h1' : Real.log (q : ℝ) / Real.log 2 ≤ 0.03 * √x := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [hlogq_sqx, hlog2_gt, hsqx0.le]
      have h2' : (0.03 : ℝ) ≤ Real.log 2 / ((2 : ℝ) * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hlog2_gt, hpi_lt]
      nlinarith [h1', h2', hsqx0.le]
    linarith [htri, hbd0', hdiff, herr_le]

private lemma ap_bound_of_prim
    (hprim : ∀ (x2 : ℝ) (x3 : ℕ) [NeZero x3] (x5 : DirichletCharacter ℂ x3),
      (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive →
      x5 ≠ (1 : DirichletCharacter ℂ x3) →
      ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(Λ x11) * x5 ↑x11‖ ≤
        √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ))
    (x : ℝ) (q a : ℕ) (_hx100 : (100 : ℝ) ≤ x) (hq : 3 ≤ q) (ha : a.Coprime q)
    (hq2 : ↑q ^ (2 : ℕ) < x) (hx8 : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n - x / ↑q.totient ≤
      √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  have hqx : (q : ℝ) < √x := Real.lt_sqrt_of_sq_lt hq2
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hphi_pos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  let M : ℝ := √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
    Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q)
  have horth : (q.totient : ℂ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], (Λ n : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) := by
    calc (q.totient : ℂ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], (Λ n : ℂ)
        = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (if n ≡ a [MOD q] then (q.totient : ℂ) else 0) * (Λ n : ℂ) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          split_ifs <;> ring
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) * (Λ n : ℂ) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
          have heq : ((a : ZMod q) = (n : ZMod q)) ↔ n ≡ a [MOD q] := by
            rw [eq_comm, ZMod.natCast_eq_natCast_iff]
          simp [heq]
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun χ _ => by ring)
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun χ _ => (Finset.mul_sum _ _ _).symm)
  have horth_re : (q.totient : ℝ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n =
      (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re := by
    have h := congrArg Complex.re horth
    simpa only [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re] using h
  have hsplit_one :
      (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)) =
      ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  have hone_re : ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n := by
    have ha_inv : IsUnit (a : ZMod q)⁻¹ :=
      ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q), (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl,
        by rw [mul_comm, ZMod.inv_mul_eq_one_of_isUnit ha_unit]⟩, rfl⟩
    rw [MulChar.one_apply ha_inv, one_mul, Complex.re_sum]
    refine Finset.sum_le_sum (fun n _ => ?_)
    by_cases hn : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hn, mul_one, Complex.ofReal_re]
    · rw [MulChar.map_nonunit _ hn, mul_zero, Complex.zero_re]
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hprincipal : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n) - x ≤ M := by
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi (riemannZeta_ne_zero_of_grh hGRH) x
      (by linarith)
    have hle : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n) - x ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) := by
      have h1' := (le_abs_self _).trans hsch
      linarith [show √x * (Real.log x) ^ 2 / (8 * Real.pi) =
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) by ring]
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hsqx_nn : 0 ≤ √x := Real.sqrt_nonneg x
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hextra : 0 ≤ √x * (Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by positivity
    dsimp [M]
    nlinarith
  have hnonprinc : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      (χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re ≤ M := by
    intro χ hχ_mem
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    have hnorm1 : ‖χ (a : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
    have hnorm2 := prim_char_mod_bound hprim χ hx8 hq hqx hχ1
    calc ‖χ (a : ZMod q)⁻¹‖ * ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖
        ≤ 1 * ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ :=
          mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)
      _ = ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ := one_mul _
      _ ≤ M := hnorm2
  have hsum_nonprinc : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re ≤
      ((q.totient - 1 : ℕ) : ℝ) * M := by
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum hnonprinc).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, nsmul_eq_mul]
  have hcomb : (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n -
      x / ↑q.totient) ≤ (q.totient : ℝ) * M := by
    have h1' : (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n -
        x / ↑q.totient) =
        (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n) - x := by
      field_simp [hphi_pos.ne']
    rw [h1', horth_re, hsplit_one, Complex.add_re]
    have hphi_ge1 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
    have hphi_ge1 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
    have hcard_eq : (1 : ℝ) + ((q.totient - 1 : ℕ) : ℝ) = (q.totient : ℝ) := by
      have : 1 + (q.totient - 1) = q.totient := by omega
      exact_mod_cast this
    calc ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
            ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re +
          (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re - x
        ≤ ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n) - x) + ((q.totient - 1 : ℕ) : ℝ) * M := by
          linarith [hone_re, hsum_nonprinc]
      _ ≤ M + ((q.totient - 1 : ℕ) : ℝ) * M := by linarith [hprincipal]
      _ = (1 + ((q.totient - 1 : ℕ) : ℝ)) * M := by ring
      _ = (q.totient : ℝ) * M := by rw [hcard_eq]
  exact le_of_mul_le_mul_left hcomb hphi_pos

end Task702cd4b33528850db52a665a_ortho

/-!
## Lower-bound version (adapted from `Conjectures.Cuts.Taskbd6e4b66b25b700fab02fa07`)

The twisted-sum bound above is symmetric, so the same orthogonality expansion gives the
*lower* bound `-√x E ≤ ψ(x; q, a) - x / φ(q)`.  The only new ingredient is a lower bound
for the principal character part: `x - ∑_{(n,q)=1} Λ(n) ≤ √x E`, which combines
Schoenfeld's bound for `ψ(x) - x` with the Euler-factor loss `∑_{(n,q)>1} Λ(n) ≤
(log q / log 2) log x ≤ √x log q log x / (2π)`.
-/

section Task702cd4b33528850db52a665a_lower

open Complex Real
open scoped BigOperators ArithmeticFunction

private lemma nonunit_mangoldt_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬ n.Coprime q, Λ n ≤
      (Real.log (q : ℝ) / Real.log 2) * Real.log x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith [show (10 : ℝ) ^ (8 : ℕ) ≤ x from hx]
  have hx0 : 0 < x := by positivity
  have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h1 : ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬ n.Coprime q, Λ n =
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hpp : IsPrimePow n
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hsub : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p ⌊x⌋₊)).image (fun k => p ^ k)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image] at hn ⊢
    rcases hn with ⟨⟨_, hn_le⟩, hpp, hncop⟩
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp_ncop : ¬ p.Coprime q := fun hc => hncop (hc.pow_left k)
    have hp_dvd : p ∣ q := hp.dvd_iff_not_coprime.mpr hp_ncop
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩, k, ⟨hk, ?_⟩, rfl⟩
    exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hn_le
  have h2 : ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Coprime q), Λ n ≤
      ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    refine (sum_biUnion_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    exact Finset.sum_le_sum (fun p _ => sum_image_le_of_nonneg _ _ _ (fun _ =>
      ArithmeticFunction.vonMangoldt_nonneg))
  have h3 : ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) ≤
      (q.primeFactors.card : ℝ) * Real.log x := by
    calc ∑ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k)
        ≤ ∑ p ∈ q.primeFactors, Real.log x := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
          have hterm_k : ∀ k ∈ Finset.Icc 1 (Nat.log p ⌊x⌋₊), Λ (p ^ k) = Real.log p := by
            intro k hk
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
          rw [Finset.sum_congr rfl hterm_k, Finset.sum_const, Nat.card_Icc]
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          have hpow_le : (p : ℝ) ^ Nat.log p ⌊x⌋₊ ≤ x := by
            have hnat : p ^ Nat.log p ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self p (by omega)
            have h1' : ((p ^ Nat.log p ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
            push_cast at h1'
            exact h1'.trans (Nat.floor_le hx0.le)
          have hpow_pos : 0 < (p : ℝ) ^ Nat.log p ⌊x⌋₊ := by
            have : (0 : ℝ) < p := by exact_mod_cast hp_prime.pos
            positivity
          calc (Nat.log p ⌊x⌋₊ : ℝ) * Real.log p
              = Real.log ((p : ℝ) ^ Nat.log p ⌊x⌋₊) := (Real.log_pow (p : ℝ) (Nat.log p ⌊x⌋₊)).symm
            _ ≤ Real.log x := Real.log_le_log hpow_pos hpow_le
      _ = (q.primeFactors.card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    have hpow_le_q : 2 ^ q.primeFactors.card ≤ q := by
      have h1' : 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by
        rw [Finset.prod_const]
      have h2' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      have h3' : ∏ p ∈ q.primeFactors, p ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      omega
    have hpow_le_qR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast hpow_le_q
    exact Real.log_le_log (by positivity) hpow_le_qR
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  exact h1.trans_le (h2.trans (h3.trans (mul_le_mul_of_nonneg_right hcard hlogx_nn)))

private lemma two_pi_le_sqrt_mul_log2 {x : ℝ} (hx : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    2 * Real.pi ≤ √x * Real.log 2 := by
  have hsq : (10000 : ℝ) ≤ √x := by
    have h10_8 : (10000 : ℝ) ^ 2 = (10 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000), h10_8]
    exact Real.sqrt_le_sqrt hx
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi : Real.pi < (3.15 : ℝ) := by linarith [Real.pi_lt_d2]
  nlinarith

private lemma ap_lower_bound_of_prim
    (hprim : ∀ (x2 : ℝ) (x3 : ℕ) [NeZero x3] (x5 : DirichletCharacter ℂ x3),
      (10 : ℝ) ^ (8 : ℕ) ≤ x2 → (3 : ℕ) ≤ x3 → ↑x3 < √x2 → x5.IsPrimitive →
      x5 ≠ (1 : DirichletCharacter ℂ x3) →
      ‖∑ x11 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(Λ x11) * x5 ↑x11‖ ≤
        √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
          Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
          (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ))
    (x : ℝ) (q a : ℕ) (_hx100 : (100 : ℝ) ≤ x) (hq : 3 ≤ q) (ha : a.Coprime q)
    (hq2 : ↑q ^ (2 : ℕ) < x) (hx8 : (10 : ℝ) ^ (8 : ℕ) ≤ x) :
    -(√x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q)) ≤
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n - x / ↑q.totient := by
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  have hqx : (q : ℝ) < √x := Real.lt_sqrt_of_sq_lt hq2
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hphi_pos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  let M : ℝ := √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
    Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi) +
    (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q)
  have horth : (q.totient : ℂ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], (Λ n : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) := by
    calc (q.totient : ℂ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], (Λ n : ℂ)
        = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (if n ≡ a [MOD q] then (q.totient : ℂ) else 0) * (Λ n : ℂ) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          split_ifs <;> ring
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) * (Λ n : ℂ) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
          have heq : ((a : ZMod q) = (n : ZMod q)) ↔ n ≡ a [MOD q] := by
            rw [eq_comm, ZMod.natCast_eq_natCast_iff]
          simp [heq]
      _ = ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, ∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun χ _ => by ring)
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            χ (a : ZMod q)⁻¹ * ((Λ n : ℂ) * χ (n : ZMod q)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun χ _ => (Finset.mul_sum _ _ _).symm)
  have horth_re : (q.totient : ℝ) * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n =
      (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re := by
    have h := congrArg Complex.re horth
    simpa only [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_re] using h
  have hsplit_one :
      (∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)) =
      ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  -- the principal character part, from below
  have ha_inv : IsUnit (a : ZMod q)⁻¹ :=
    ⟨⟨(a : ZMod q)⁻¹, (a : ZMod q), (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl,
      by rw [mul_comm, ZMod.inv_mul_eq_one_of_isUnit ha_unit]⟩, rfl⟩
  have hre_eq : ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re =
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n -
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬ n.Coprime q, Λ n := by
    rw [MulChar.one_apply ha_inv, one_mul, Complex.re_sum, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases hcop : n.Coprime q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      rw [MulChar.one_apply hu, mul_one, Complex.ofReal_re]
      simp [hcop]
    · have hu : ¬ IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).not.mpr hcop
      rw [MulChar.map_nonunit _ hu, mul_zero, Complex.zero_re]
      simp [hcop]
  have hprincipal : x - ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re ≤ M := by
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi (riemannZeta_ne_zero_of_grh hGRH) x
      (by linarith)
    have hpsi : x - (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n) ≤
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) := by
      have h1' := neg_le_of_abs_le hsch
      linarith [show √x * (Real.log x) ^ 2 / (8 * Real.pi) =
        √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) by ring]
    have hnonunit := nonunit_mangoldt_le (by omega : 1 ≤ q) hx8
    have hnum : (Real.log (q : ℝ) / Real.log 2) * Real.log x ≤
        √x * (Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi)) := by
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hkey : 1 / Real.log 2 ≤ √x / ((2 : ℝ) * Real.pi) := by
        rw [div_le_div_iff₀ (Real.log_pos (by norm_num)) (by positivity)]
        linarith [two_pi_le_sqrt_mul_log2 hx8]
      calc (Real.log (q : ℝ) / Real.log 2) * Real.log x
          = (Real.log ↑q * Real.log x) * (1 / Real.log 2) := by ring
        _ ≤ (Real.log ↑q * Real.log x) * (√x / ((2 : ℝ) * Real.pi)) :=
            mul_le_mul_of_nonneg_left hkey (mul_nonneg hlogq hlogx)
        _ = √x * (Real.log ↑q * Real.log x / ((2 : ℝ) * Real.pi)) := by ring
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hextra : 0 ≤ √x * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑q) := by positivity
    rw [hre_eq]
    have halg : x - (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n -
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬ n.Coprime q, Λ n) =
        (x - ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, Λ n) +
        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with ¬ n.Coprime q, Λ n := by ring
    rw [halg]
    dsimp [M]
    linarith
  -- the non-principal characters, from below
  have hnonprinc : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      -M ≤ (χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re := by
    intro χ hχ_mem
    have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
    have hnorm2 := prim_char_mod_bound hprim χ hx8 hq hqx hχ1
    have hnorm1 : ‖χ (a : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
    have hnorm : ‖χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ M := by
      rw [norm_mul]
      calc ‖χ (a : ZMod q)⁻¹‖ * ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖
          ≤ 1 * ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ :=
            mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)
        _ = ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)‖ := one_mul _
        _ ≤ M := hnorm2
    have hneg := Complex.re_le_norm (-(χ (a : ZMod q)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)))
    rw [Complex.neg_re, norm_neg] at hneg
    linarith
  have hsum_nonprinc : -(((q.totient - 1 : ℕ) : ℝ) * M) ≤
      (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re := by
    rw [Complex.re_sum]
    have hle := Finset.sum_le_sum (fun χ hχ => hnonprinc χ hχ)
    have hconst : (∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (-M)) =
        -(((q.totient - 1 : ℕ) : ℝ) * M) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, nsmul_eq_mul]
      ring
    linarith
  have hcomb : -((q.totient : ℝ) * M) ≤
      (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n -
        x / ↑q.totient) := by
    have h1' : (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n -
        x / ↑q.totient) =
        (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n) - x := by
      field_simp [hphi_pos.ne']
    rw [h1', horth_re, hsplit_one, Complex.add_re]
    have hphi_ge1 : 1 ≤ q.totient := Nat.totient_pos.mpr (by omega)
    have hcard_eq : (1 : ℝ) + ((q.totient - 1 : ℕ) : ℝ) = (q.totient : ℝ) := by
      have : 1 + (q.totient - 1) = q.totient := by omega
      exact_mod_cast this
    have hsplitM : -((q.totient : ℝ) * M) = -M + -(((q.totient - 1 : ℕ) : ℝ) * M) := by
      have : (q.totient : ℝ) * M = M + ((q.totient - 1 : ℕ) : ℝ) * M := by
        rw [← hcard_eq]; ring
      linarith
    rw [hsplitM]
    have hrw : ((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
          ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re +
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re - x =
        (((1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ *
          ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)).re - x) +
        (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ (a : ZMod q)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)).re := by ring
    rw [hrw]
    linarith
  have hmul : (q.totient : ℝ) * (-M) ≤
      (q.totient : ℝ) * (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD q], Λ n -
        x / ↑q.totient) := by linarith [hcomb]
  have hmul' := hmul
  dsimp [M] at hmul'
  exact le_of_mul_le_mul_left hmul' hphi_pos

end Task702cd4b33528850db52a665a_lower

theorem Conjectures.Cuts.Task702cd4b33528850db52a665a :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
    ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 →
      ↑x3 ^ (2 : ℕ) < x2 → (10 : ℝ) ^ (8 : ℕ) ≤ x2 →
      -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
        Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤
      ∑ x10 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x10 ≡ x4 [MOD x3],
        ArithmeticFunction.vonMangoldt x10 - x2 / ↑x3.totient := by
  intro hGRH x q a hx100 hq ha hq2 hx8
  exact ap_lower_bound_of_prim (fun x2 x3 _ x5 => prim_char_bound hGRH x2 x3 x5)
    hGRH x q a hx100 hq ha hq2 hx8
