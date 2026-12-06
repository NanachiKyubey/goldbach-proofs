import Goldbach.SemiprimeSetup
import Goldbach.SieveRangeGapAuxPrime
import GRHCharacterSum

/-! Log-weighted character prefixes, and the relative error for the modulus-one prime prefix. -/

namespace Goldbach.Semiprime

open Finset Filter
open scoped Classical Topology

noncomputable section

theorem weighted_prime_prefix (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ (d : ℕ) [NeZero d], d ≤ X →
      ∀ (χ : DirichletCharacter ℂ d) (y : ℕ), y ≤ 4 * X →
        ‖(∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)) -
          (if χ = 1 then (y : ℂ) else 0)‖ ≤ C * Real.sqrt y * L X ^ 2 := by
  obtain ⟨K, hK, hGRH⟩ := majorArc_character_bound H
  refine ⟨9 * K + 4, by positivity, ?_⟩
  intro X hX d _ hd χ y hy
  have hL := PowerSavingGap.one_le_L X
  by_cases hy₂ : 2 ≤ y
  · have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
    have hd' : (d : ℝ) ≤ x X := Nat.cast_le.mpr hd
    have hy' : (y : ℝ) ≤ 4 * x X := by unfold x; exact_mod_cast hy
    have harg : 2 * (d : ℝ) * y ≤ (2 * x X) ^ 3 := calc
      _ ≤ 2 * x X * (4 * x X) := by gcongr
      _ = 8 * x X ^ 2 := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (x X)) (sub_nonneg.mpr hx)]
    have hargpos : 1 ≤ 2 * (d : ℝ) * y := calc
      1 ≤ 2 * (1 : ℝ) * 2 := by norm_num
      _ ≤ _ := by
        gcongr
        · exact_mod_cast (show 1 ≤ d from NeZero.pos d)
        · exact_mod_cast hy₂
    have hlog : Real.log (2 * (d : ℝ) * y) ≤ 3 * L X := by
      have h := Real.log_le_log (zero_lt_one.trans_le hargpos) harg
      rw [Real.log_pow] at h
      unfold L
      push_cast at h
      linarith only [h]
    have hVM := hGRH d χ y 0 hy₂ (by norm_num)
    have hone : expSum (fun _ => 1) y 0 = (y : ℂ) := by
      simp [expSum, e, Nat.card_Icc, nsmul_eq_mul]
    rw [hone] at hVM
    simp only [expSum, mul_zero, e, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      abs_zero, add_zero, Real.sqrt_one] at hVM
    have hsplit : (∑ q ∈ Icc 1 y, vM q * χ (q : ZMod d)) =
        (∑ q ∈ (Icc 1 y).filter Nat.Prime, (Real.log q : ℂ) * χ (q : ZMod d)) +
          ∑ q ∈ Icc 1 y, (Exc.npL q : ℂ) * χ (q : ZMod d) := by
      rw [sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by
        by_cases hq : q.Prime
        · simp [vM, Exc.npL, hq, ArithmeticFunction.vonMangoldt_apply_prime]
        · simp [vM, Exc.npL, hq]
    have hnp : ‖∑ q ∈ Icc 1 y, (Exc.npL q : ℂ) * χ (q : ZMod d)‖ ≤
        2 * Real.sqrt y * Real.log (y : ℝ) := by
      have hi : Icc 1 y = Ioc 0 y := by ext q; simp only [mem_Icc, mem_Ioc]; omega
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := Exc.npL) fun q _ => ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Exc.npL_nonneg q)]
        exact mul_le_of_le_one_right (Exc.npL_nonneg q) (χ.norm_le_one _)
      · rw [hi]
        exact Exc.sum_npL_le (by omega)
    have hylog : Real.log (y : ℝ) ≤ 2 * L X ^ 2 := by
      have h := Real.log_le_log (by positivity : 0 < (y : ℝ))
        (hy'.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (zero_le_one.trans hx)] :
          4 * x X ≤ (2 * x X) ^ 2))
      rw [Real.log_pow] at h
      push_cast at h
      unfold L at hL ⊢
      nlinarith only [h, hL, sq_nonneg (Real.log (2 * x X))]
    rw [eq_sub_of_add_eq hsplit.symm, sub_right_comm]
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ K * Real.sqrt y * (3 * L X) ^ 2 + 2 * Real.sqrt y * (2 * L X ^ 2) :=
        add_le_add (hVM.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.log_nonneg hargpos) hlog 2) (by positivity)))
          (hnp.trans (mul_le_mul_of_nonneg_left hylog (by positivity)))
      _ = _ := by ring
  · have hempty : (Icc 1 y).filter Nat.Prime = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      have := (mem_filter.mp hq).2.two_le
      have := (mem_Icc.mp (mem_filter.mp hq).1).2
      omega
    rw [hempty, sum_empty, zero_sub, norm_neg]
    rcases Nat.eq_zero_or_pos y with rfl | hy₀
    · simp
    · have h : y = 1 := by omega
      subst y
      have hbig : 1 ≤ (9 * K + 4) * L X ^ 2 := calc
        1 ≤ (9 * K + 4) * 1 ^ 2 := by nlinarith only [hK]
        _ ≤ _ := by gcongr
      push_cast
      rw [Real.sqrt_one, mul_one]
      split_ifs <;> simp_all [hbig.trans' zero_le_one]

lemma eventually_theta_error (H : DirichletLZerosOnLine) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, |Chebyshev.theta u - u| ≤ δ * u := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound H
  have hscale : Tendsto (fun u : ℝ => 2 * u) atTop atTop :=
    (tendsto_id (α := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left (2 * (K + 2))).bound hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp hscale).eventually_ge_atTop 1, hscale.eventually hsmall]
    with u hu hlog huSmall
  change 1 ≤ Real.log (2 * u) at hlog
  have hu₀ : 0 ≤ u := by linarith
  have hlogu : Real.log u ≤ Real.log (2 * u) := Real.log_le_log (by linarith) (by linarith)
  have hlogsq : Real.log (2 * u) ≤ Real.log (2 * u) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ Real.log (2 * u) by linarith) (sub_nonneg.mpr hlog)]
  have hψ : |Chebyshev.psi u - u| ≤ K * Real.sqrt u * Real.log (2 * u) ^ 2 := by
    have hI : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by ext n; simp only [mem_Ioc, mem_Icc]; omega
    have hf : (Icc 1 ⌊u⌋₊).filter (fun n => n ≡ 0 [MOD 1]) = Icc 1 ⌊u⌋₊ :=
      filter_true_of_mem fun n _ => by simp [Nat.ModEq, Nat.mod_one]
    simpa [Chebyshev.psi, hI, hf] using hprog 1 0 (Nat.coprime_one_right 0) u hu
  have hpow : |Chebyshev.theta u - Chebyshev.psi u| ≤
      2 * Real.sqrt u * Real.log (2 * u) ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi u))]
    exact (Chebyshev.psi_sub_theta_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hlogu.trans hlogsq) (by positivity))
  change ‖(2 * (K + 2)) * Real.log (2 * u) ^ (2 : ℝ)‖ ≤ δ * ‖(2 * u) ^ (1 / 2 : ℝ)‖ at huSmall
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at huSmall
  have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hbudget : (K + 2) * Real.log (2 * u) ^ 2 ≤ δ * Real.sqrt u := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg u)) hδ.le
    linarith only [huSmall.trans h]
  calc
    |Chebyshev.theta u - u| ≤ |Chebyshev.theta u - Chebyshev.psi u| + |Chebyshev.psi u - u| := abs_sub_le ..
    _ ≤ 2 * Real.sqrt u * Real.log (2 * u) ^ 2 + K * Real.sqrt u * Real.log (2 * u) ^ 2 := add_le_add hpow hψ
    _ = Real.sqrt u * ((K + 2) * Real.log (2 * u) ^ 2) := by ring
    _ ≤ Real.sqrt u * (δ * Real.sqrt u) := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = δ * u := by rw [mul_left_comm, Real.mul_self_sqrt hu₀]

end

end Goldbach.Semiprime
