import Goldbach.SieveRangeDefs
import Goldbach.PowerSavingElementary
import Goldbach.PowerSavingShellAuxFourier

/-! Divisor counts and the two Fourier square sums used for the grid levels. -/

namespace Goldbach

open Finset
open scoped Classical

theorem sr_divisor_budget_of : sr_divisor_budget := by
  intro δ hδ
  let p : PSExponents :=
    { c := 1 / 12
      s := min (1 / 160) (10000 * δ)
      c_pos := by norm_num
      c_lt := by norm_num
      s_pos := lt_min (by norm_num) (by positivity)
      margin := by
        have h := min_le_left (1 / 160 : ℝ) (10000 * δ)
        norm_num [rangeGap]
        linarith }
  have hξ : ξ p ≤ δ := by
    change min (1 / 160 : ℝ) (10000 * δ) / 10000 ≤ δ
    linarith [min_le_right (1 / 160 : ℝ) (10000 * δ)]
  obtain ⟨X₁, hX₁, hdiv⟩ := ps_divisor_budget_of p
  refine ⟨X₁, hX₁, fun X hX n hn hnX => (hdiv X hX n hn hnX).1.trans ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hξ

namespace SieveRangeLevels

lemma gridFourier_eq (X : ℕ) (A : Finset ℕ) (k : ℕ) :
    gridFourier (Aℤ A) (P X) k = srAhat A (α_k X k) := by
  simp only [srAhat, gridFourier, Aℤ, sum_map, Function.Embedding.coeFn_mk,
    α_k, gridPoint, mul_div_assoc]
  refine sum_congr rfl fun n _ => ?_
  change e (((n : ℤ) : ℝ) * _) = _
  rw [Int.cast_natCast]

lemma P_pos (X : ℕ) : 0 < (P X : ℝ) := by unfold P; positivity

lemma L_pos {X : ℕ} (hx : 1 ≤ x X) : 0 < L X := by
  unfold L
  linarith only [Real.log_nonneg (show 1 ≤ 2 * x X by linarith only [hx])]

lemma eta_pos {X : ℕ} (hx : 1 ≤ x X) : 0 < srEta X :=
  one_div_pos.mpr (pow_pos (L_pos hx) _)

private lemma offset_square_sum_le (A : Finset ℕ) (q : ℕ) (hq : 0 < q) (β : ℝ) :
    (∑ b ∈ range q, ‖srAhat A ((b : ℝ) / q + β)‖ ^ 2) ≤
      ∑ n ∈ A, ∑ t ∈ A, if (q : ℤ) ∣ (n : ℤ) - t then (q : ℝ) else 0 := by
  have hphase (n b : ℕ) :
      e ((n : ℝ) * ((b : ℝ) / q + β)) = e ((n : ℝ) * β) * e ((n : ℝ) * b / q) := by
    rw [← Fourier.e_add]
    congr 1
    ring
  have hkernel := Fourier.kernel_sum q hq A A (fun n => e ((n : ℝ) * β))
    (fun t => e (-((t : ℝ) * β)))
    (fun n b => e ((n : ℝ) * b / q)) (fun t b => e (-((t : ℝ) * b / q)))
    (fun _ => 1) (fun n t => (n : ℤ) - t) (by
      intro n t b
      rw [mul_one, ← Fourier.e_add]
      congr 1
      push_cast
      ring)
  have hsum :
      (∑ b ∈ range q, ((‖srAhat A ((b : ℝ) / q + β)‖ : ℝ) : ℂ) ^ 2) =
        ∑ n ∈ A, ∑ t ∈ A, e ((n : ℝ) * β) * e (-((t : ℝ) * β)) *
          (if (q : ℤ) ∣ (n : ℤ) - t then (q : ℂ) else 0) := by
    rw [← hkernel]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_one, ← Complex.mul_conj', srAhat]
    simp only [hphase, map_sum, map_mul, Fourier.conj_e]
  calc
    _ = (∑ b ∈ range q, ((‖srAhat A ((b : ℝ) / q + β)‖ : ℝ) : ℂ) ^ 2).re := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
    _ ≤ _ := by
      rw [hsum]
      simp only [Complex.re_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun t _ => ?_
      split_ifs
      · exact (Complex.re_le_norm _).trans_eq (by simp [Exc.norm_e])
      · simp

private lemma offset_moduli_le {X Q' n t : ℕ} (hn : n ∈ Icc X (Y X))
    (ht : t ∈ Icc X (Y X)) :
    (∑ q ∈ J_N Q', if (q : ℤ) ∣ (n : ℤ) - t then (q : ℝ) else 0) ≤
      (if n = t then 2 * (Q' : ℝ) ^ 2 else 0) + 2 * Q' * (srMaxDiv X : ℝ) := by
  have hq {q : ℕ} (hq : q ∈ J_N Q') : (q : ℝ) ≤ 2 * Q' :=
    by exact_mod_cast (mem_Ico.mp hq).2.le
  by_cases hnt : n = t
  · subst t
    have hcard : (J_N Q').card = Q' := by unfold J_N; rw [Nat.card_Ico]; omega
    simp only [sub_self, dvd_zero, if_true]
    calc
      _ ≤ ∑ _q ∈ J_N Q', 2 * (Q' : ℝ) := sum_le_sum fun _ h => hq h
      _ = 2 * (Q' : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · let diff := ((n : ℤ) - t).natAbs
    have hdiff : diff ∈ Icc 1 X := by
      have ⟨hnlo, hnhi⟩ := mem_Icc.mp hn
      have ⟨htlo, hthi⟩ := mem_Icc.mp ht
      unfold Y at hnhi hthi
      exact mem_Icc.mpr ⟨Int.natAbs_sub_pos_iff.mpr (by exact_mod_cast hnt), by dsimp [diff]; omega⟩
    have hsubset : (J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ (n : ℤ) - t) ⊆ diff.divisors := by
      intro q hq'
      have hdvd := Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hq').2
      rw [Int.natAbs_natCast] at hdvd
      exact Nat.mem_divisors.mpr ⟨hdvd, by have := (mem_Icc.mp hdiff).1; omega⟩
    have hcard : ((J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ (n : ℤ) - t)).card ≤ srMaxDiv X :=
      (card_le_card hsubset).trans (Finset.le_sup (f := fun n => n.divisors.card) hdiff)
    rw [if_neg hnt, zero_add, ← sum_filter]
    calc
      _ ≤ ∑ _q ∈ (J_N Q').filter (fun q : ℕ => (q : ℤ) ∣ (n : ℤ) - t), 2 * (Q' : ℝ) :=
        sum_le_sum fun _ h => hq (mem_filter.mp h).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)

private lemma target_parseval {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X)) :
    ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 = (P X : ℝ) * m A := by
  have hP := PowerSavingShell.twice_Y_lt_P X
  have hPv := Fourier.parseval_gen (P X) (Nat.cast_pos.mp (P_pos X)) A
    (fun _ => 1) (fun n => (n : ℤ)) (by
      intro n hn t ht hdvd
      have hn' := (mem_Icc.mp (hA hn)).2
      have ht' := (mem_Icc.mp (hA ht)).2
      have hzero : (n : ℤ) - (t : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd hdvd
        rw [abs_lt]
        constructor <;> omega
      omega)
  simpa only [gridFourier_eq, srAhat, α_k, gridPoint, grid, m, one_mul, Int.cast_natCast,
    mul_div_assoc, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] using hPv

end SieveRangeLevels

open SieveRangeLevels

theorem sr_offset_l2_of : sr_offset_l2 := by
  intro X Q' A β hQ hA
  calc
    _ ≤ ∑ q ∈ J_N Q', ∑ n ∈ A, ∑ t ∈ A, if (q : ℤ) ∣ (n : ℤ) - t then (q : ℝ) else 0 :=
      sum_le_sum fun q hq => offset_square_sum_le A q (hQ.trans (mem_Ico.mp hq).1) β
    _ = ∑ n ∈ A, ∑ t ∈ A, ∑ q ∈ J_N Q', if (q : ℤ) ∣ (n : ℤ) - t then (q : ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun n _ => sum_comm
    _ ≤ ∑ n ∈ A, ∑ t ∈ A,
        ((if n = t then 2 * (Q' : ℝ) ^ 2 else 0) + 2 * Q' * (srMaxDiv X : ℝ)) :=
      sum_le_sum fun _ hn => sum_le_sum fun _ ht => offset_moduli_le (hA hn) (hA ht)
    _ = ∑ _n ∈ A, (2 * (Q' : ℝ) ^ 2 + m A * (2 * Q' * (srMaxDiv X : ℝ))) := by
      refine sum_congr rfl fun n hn => ?_
      rw [sum_add_distrib, sum_ite_eq, if_pos hn, sum_const, nsmul_eq_mul, m]
    _ = _ := by rw [sum_const, nsmul_eq_mul, m]; ring

theorem sr_spectrum_size_of : sr_spectrum_size := by
  intro X A hX hA hsub
  have hm : 0 < m A := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hη := eta_pos (Nat.one_le_cast.mpr (show 1 ≤ X by omega))
  have hs : ((srSpec X A).card : ℝ) * (srEta X * m A) ^ 2 ≤ (P X : ℝ) * m A := calc
    _ = ∑ _k ∈ srSpec X A, (srEta X * m A) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ srSpec X A, ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum fun _ hk => pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2
    _ ≤ ∑ k ∈ grid (P X), ‖gridFourier (Aℤ A) (P X) k‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := target_parseval hsub
  rw [div_le_div_iff₀ (P_pos X) (by positivity : 0 < srEta X ^ 2 * m A), one_mul]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = ((srSpec X A).card : ℝ) * (srEta X * m A) ^ 2 := by ring
    _ ≤ (P X : ℝ) * m A := hs
    _ = _ := mul_comm _ _

end Goldbach
