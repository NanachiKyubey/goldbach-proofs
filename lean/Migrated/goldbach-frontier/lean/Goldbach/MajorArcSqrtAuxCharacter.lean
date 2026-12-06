import Goldbach.MajorArcSqrtAuxBlock
import MellinAPClasses

/-! Summing dyadic blocks and passing from a primitive character to its original modulus. -/

namespace Goldbach

open Finset GoldbachBridge.GRHTransfer
open scoped Classical

private theorem centered_prefix_two {q : ℕ} (χ : DirichletCharacter ℂ q) (β : ℝ) :
    ‖∑ n ∈ Icc 1 2, majorArcCentered χ n * e (n * β)‖ ≤ 4 := by
  have hprincipal : ‖majorArcPrincipal χ‖ ≤ 1 := by
    unfold majorArcPrincipal
    split_ifs <;> simp
  calc
    _ ≤ ∑ _n ∈ Icc 1 2, (2 : ℝ) := by
      apply (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n hn
      rw [norm_mul, norm_e, mul_one, majorArcCentered]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (mem_Icc.mp hn).2
      have hv : ‖vM n‖ ≤ 1 := by
        rw [vM, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_sub_one_of_pos (by linarith only [hn1])).trans (by linarith only [hn2]))
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have hχn := mul_le_mul hv (χ.norm_le_one (n : ZMod q)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [hχn, hprincipal]
    _ = 4 := by norm_num [Finset.sum_const, nsmul_eq_mul]

private theorem majorArc_primitive_prefix (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (N : ℕ) (β : ℝ), 2 ≤ N → |β| ≤ 1 / 2 →
        ‖∑ n ∈ Icc 1 N, majorArcCentered χ n * e (n * β)‖ ≤
          K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨C, hC, hblock⟩ := majorArc_primitive_block H
  let K := 10 * C + 4
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro q _ χ hχ N β hN hβ
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let S (k : ℕ) := Real.sqrt (1 + (k : ℝ) * |β|)
  let L (k : ℕ) := Real.log (2 * (q : ℝ) * k)
  let F (k : ℕ) := Real.sqrt k * S k * L k ^ 2
  let f (n : ℕ) := majorArcCentered χ n * e (n * β)
  suffices h : ‖∑ n ∈ Icc 1 N, f n‖ ≤ K * F N by
    simpa only [F, f, S, L, mul_assoc] using h
  revert hN
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
    by_cases hb : N = 2
    · subst N
      have hF : 1 ≤ F 2 := by
        have hlog : 1 ≤ L 2 := majorArc_log_one_le hq (by norm_num)
        have ht : 1 ≤ S 2 := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
        have hs : 1 ≤ Real.sqrt (2 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hs ht)
          (by nlinarith only [hlog, sq_nonneg (L 2 - 1)])
      exact (centered_prefix_two χ β).trans (calc
        (4 : ℝ) ≤ K := by dsimp [K]; linarith only [hC]
        _ ≤ K * F 2 := le_mul_of_one_le_right hK.le hF)
    · let M := (N + 1) / 2
      have hM : 2 ≤ M := by dsimp [M]; omega
      have hMN : M < N := by dsimp [M]; omega
      have hNM : N ≤ 2 * M := by dsimp [M]; omega
      have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hmn : (M : ℝ) ≤ N := by exact_mod_cast hMN.le
      have hmR : (3 : ℝ) * (M : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (show 3 * M ≤ 2 * N by dsimp [M]; omega)
      have hs : Real.sqrt M ≤ (9 / 10 : ℝ) * Real.sqrt N := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg M)]
        linarith only [hmR, hn]
      have hS : S M ≤ S N := Real.sqrt_le_sqrt
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmn (abs_nonneg β)))
      have hL0 : 0 ≤ L M := (by norm_num : (0 : ℝ) ≤ 1).trans (majorArc_log_one_le hq hm)
      have hL : L M ^ 2 ≤ L N ^ 2 :=
        pow_le_pow_left₀ hL0 (majorArc_log_mono hq le_rfl hm hmn) 2
      have hF : F M ≤ (9 / 10 : ℝ) * F N := calc
        _ ≤ ((9 / 10 : ℝ) * Real.sqrt N * S N) * L N ^ 2 := by
          exact mul_le_mul (mul_le_mul hs hS (Real.sqrt_nonneg _)
            (by positivity)) hL (sq_nonneg _) (by positivity)
        _ = _ := by dsimp only [F]; ring
      have hF₀ : 0 ≤ F N := by dsimp [F, S]; positivity
      have hF' : F M ≤ F N := hF.trans (by linarith only [hF₀])
      have hlow := (ih M hMN hM).trans (mul_le_mul_of_nonneg_left hF hK.le)
      have hhigh : ‖∑ n ∈ Ioc M N, f n‖ ≤ C * F M := by
        simpa only [f, F, S, L, mul_assoc] using hblock q χ hχ M N β hM hMN.le hNM hβ
      have hsplit : Icc 1 N = Icc 1 M ∪ Ioc M N := by
        ext n
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      have hdis : Disjoint (Icc 1 M) (Ioc M N) :=
        disjoint_left.mpr fun _ ha hb => (not_lt_of_ge (mem_Icc.mp ha).2) (mem_Ioc.mp hb).1
      rw [hsplit, sum_union hdis]
      calc
        _ ≤ K * ((9 / 10 : ℝ) * F N) + C * F N :=
          (norm_add_le _ _).trans (add_le_add hlow
            (hhigh.trans (mul_le_mul_of_nonneg_left hF' hC.le)))
        _ ≤ K * F N := by
          dsimp only [K]
          nlinarith only [hF₀]

private theorem primitive_twist_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ) :
    ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        expSum (fun n => vM n * χ.primitiveCharacter (n : ZMod χ.conductor)) N β‖ ≤
      (Nat.log 2 N : ℝ) * Real.log q := by
  simp only [expSum, ← sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (if ¬ n.Coprime q then ArithmeticFunction.vonMangoldt n else 0) := by
      apply (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n _
      rw [norm_mul, norm_e, mul_one]
      by_cases hc : n.Coprime q
      · simp [hc, mellin_primitive_apply_of_coprime χ hc]
      · have hzero : χ (n : ZMod q) = 0 :=
          χ.map_nonunit (fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h))
        simp only [hzero, hc, not_false_eq_true, if_true, mul_zero, zero_sub, norm_neg,
          norm_mul, vM, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_left (χ.primitiveCharacter.norm_le_one _)
          ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)
    _ ≤ _ := by
      rw [← sum_filter]
      exact GlobalTheory.MangoldtSeries.sum_not_coprime_le q N (NeZero.ne q)

/-- Sharp-cutoff Mangoldt sums with additive twist, uniformly over all Dirichlet
characters, including the principal and imprimitive characters. -/
theorem majorArc_character_bound (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ),
      2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤
        K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨K, hK, hprim⟩ := majorArc_primitive_prefix H
  refine ⟨K + 8, by positivity, ?_⟩
  intro q _ χ N β hN hβ
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast NeZero.pos χ.conductor
  have hcq : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let M := if χ = 1 then expSum (fun _ => 1) N β else 0
  let T := Real.sqrt (1 + (N : ℝ) * |β|)
  let L := Real.log (2 * (q : ℝ) * N)
  have hmain :
      majorArcPrincipal χ.primitiveCharacter * expSum (fun _ => 1) N β = M := by
    simp only [majorArcPrincipal, mellin_primitive_eq_one_iff, M, ite_mul, one_mul, zero_mul]
  have hs : (∑ n ∈ Icc 1 N, majorArcCentered χ.primitiveCharacter n * e (n * β)) =
      expSum (fun n => vM n * χ.primitiveCharacter (n : ZMod χ.conductor)) N β - M := by
    simpa only [majorArcCentered, sub_mul, sum_sub_distrib, expSum, one_mul, ← mul_sum] using
      congrArg (fun x => expSum (fun n => vM n * χ.primitiveCharacter (n : ZMod χ.conductor)) N β - x) hmain
  have hb := hprim χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive N β hN hβ
  rw [hs] at hb
  have hlog : Real.log (2 * (χ.conductor : ℝ) * N) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 1).trans (majorArc_log_one_le hc hn))
      (majorArc_log_mono hc hcq hn le_rfl) 2
  have hP : ‖expSum (fun n => vM n * χ.primitiveCharacter (n : ZMod χ.conductor)) N β - M‖ ≤
      K * Real.sqrt N * T * L ^ 2 :=
    hb.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hE : (Nat.log 2 N : ℝ) * Real.log q ≤ 8 * Real.sqrt N * T * L ^ 2 := by
    refine (majorArc_log_product_bound q N hN).trans ?_
    have hsN : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hn])
    have hT : 1 ≤ T := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have ht := one_le_mul_of_one_le_of_one_le hsN hT
    have h := mul_le_mul_of_nonneg_right ht (show 0 ≤ 8 * L ^ 2 by positivity)
    nlinarith only [h]
  change ‖expSum (fun n => vM n * χ (n : ZMod q)) N β - M‖ ≤
    (K + 8) * Real.sqrt N * T * L ^ 2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ((primitive_twist_error χ N β).trans hE) hP).trans_eq (by ring))

end Goldbach
