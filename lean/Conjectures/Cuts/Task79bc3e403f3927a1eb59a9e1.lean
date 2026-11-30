import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace Task79bc3e40Work

open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

/-! ### Section 1: Mertens interval, 1D Euler product lower bound, and twin prime constant -/

section MertensAndTwinConst

open OAI.LargePrimeGaps

private lemma theta_err_polylog :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ t : ℝ, x0 ≤ t →
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
          C * t / (Real.log t) ^ 2 := by
  obtain ⟨M, hM, x1, hx1, hSW⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  have hlog2 : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (2 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    eventually_log_rpow_le_rpow 2 (by norm_num)
  have hlog3 : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ (3 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    eventually_log_rpow_le_rpow 3 (by norm_num)
  have hpow : ∀ᶠ t : ℝ in atTop, (4 : ℝ) ≤ t ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 4
  have hlog_ge : ∀ᶠ t : ℝ in atTop, (1 : ℝ) ≤ Real.log t :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨x2, hx2⟩ := eventually_atTop.mp (hlog2.and (hlog3.and (hpow.and hlog_ge)))
  refine ⟨M + 1, by linarith, max 4 (max x1 x2), le_max_left _ _, ?_⟩
  intro t ht
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht
  have htx1 : x1 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htx2 : x2 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  obtain ⟨hl2, hl3, hp4, hlg1⟩ := hx2 t htx2
  have htpos : 0 < t := by linarith
  have hlogpos : 0 < Real.log t := by linarith
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    change (1 : DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  have h1le : ((1 : ℕ) : ℝ) ≤ (Real.log t) ^ (1 : ℝ) := by
    simpa using hlg1
  have hsw := hSW t htx1 1 (by decide) h1le (1 : DirichletCharacter ℂ 1) hprim
  have hpre : primeCharacterPrefix t (1 : DirichletCharacter ℂ 1) =
      ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
    unfold primeCharacterPrefix
    have hIcc : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ :=
      (Finset.Icc_succ_left_eq_Ioc 0 ⌊t⌋₊).symm
    rw [hIcc]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have hone : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit ((n : ZMod 1)) := by
        rw [Subsingleton.elim (n : ZMod 1) (1 : ZMod 1)]
        exact isUnit_one
      exact MulChar.one_apply hu
    rw [hone, one_mul]
  have herr : primeCharacterError t (1 : DirichletCharacter ℂ 1) =
      (((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t : ℝ) : ℂ) := by
    unfold primeCharacterError
    rw [hpre, ite_eq_left rfl]
    push_cast
    rfl
  rw [herr, Complex.norm_real, Real.norm_eq_abs] at hsw
  have hsw' : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| ≤
      M * t / (Real.log t) ^ 2 := by
    refine hsw.trans_eq ?_
    rw [Real.rpow_neg hlogpos.le, show (Real.log t) ^ (2 : ℝ) = (Real.log t) ^ 2 by
      exact_mod_cast Real.rpow_natCast (Real.log t) 2, div_eq_mul_inv, mul_assoc]
  have hpt := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
  dsimp only at hpt
  have hlog4_le : Real.log 4 ≤ 2 := by
    have hlt : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hlt
  have hpt_small : Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤
      t / (Real.log t) ^ 2 := by
    rw [le_div_iff₀ (pow_pos hlogpos 2)]
    have h1 : Real.log 4 * Real.sqrt t * (Real.log t) ^ 2 ≤ t / 2 := by
      have hsq : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
      rw [hsq]
      have hl2' : (Real.log t) ^ 2 ≤ t ^ (1 / 4 : ℝ) := by
        simpa [Real.rpow_natCast] using hl2
      have hmul : Real.log 4 * t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2 ≤
          2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := by
        have hstep1 : Real.log 4 * t ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog4_le (Real.rpow_nonneg htpos.le _)
        exact mul_le_mul hstep1 hl2' (sq_nonneg _) (by positivity)
      have hcomb : 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 ≤ t := by
        have h4 : 4 * t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg htpos.le _)
        have hsum1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add htpos]; norm_num
        have hsum2 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by
          rw [← Real.rpow_add htpos]; norm_num
        rw [hsum2] at h4
        linarith [show 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 = 4 * t ^ (3 / 4 : ℝ) by
          rw [← hsum1]; ring]
      linarith
    have h2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t * (Real.log t) ^ 2 ≤ t / 2 := by
      have hl3' : (Real.log t) ^ 3 ≤ t ^ (1 / 4 : ℝ) := by
        simpa [Real.rpow_natCast] using hl3
      have hcube : Real.log t * (Real.log t) ^ 2 = (Real.log t) ^ 3 := by ring
      have hle1 : 2 * t ^ (1 / 3 : ℝ) * Real.log t * (Real.log t) ^ 2 ≤
          2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) := by
        rw [mul_assoc (2 * t ^ (1 / 3 : ℝ)), hcube]
        have h13 : t ^ (1 / 3 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h13 (by norm_num)) hl3'
          (pow_nonneg hlogpos.le 3) (by positivity)
      have hcomb : 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 ≤ t := by
        have h4 : 4 * t ^ (3 / 4 : ℝ) ≤ t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg htpos.le _)
        have hsum1 : t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add htpos]; norm_num
        have hsum2 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by
          rw [← Real.rpow_add htpos]; norm_num
        rw [hsum2] at h4
        linarith [show 2 * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * 2 = 4 * t ^ (3 / 4 : ℝ) by
          rw [← hsum1]; ring]
      linarith
    linarith
  have hsub : |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t| +
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))| := by
    have heq : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t =
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) - t) -
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))) := by ring
    rw [heq]
    exact abs_sub _ _
  have habs_pt : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))| ≤ t / (Real.log t) ^ 2 := by
    rw [abs_of_nonneg hpt.1]
    exact hpt.2.trans hpt_small
  have hsum_add : M * t / (Real.log t) ^ 2 + t / (Real.log t) ^ 2 =
      (M + 1) * t / (Real.log t) ^ 2 := by ring
  linarith

private lemma mertens_Ioc_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ a b : ℝ, x0 ≤ a → a ≤ b →
        |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C / (Real.log a) ^ 2 := by
  obtain ⟨Cθ, hCθ, x0, hx0, hθ⟩ := theta_err_polylog
  refine ⟨3 * Cθ, by positivity, x0, hx0, ?_⟩
  intro a b ha hab
  let E : ℝ → ℝ := fun t => Cθ * t / (Real.log t) ^ 2
  have hContE : ContinuousOn E (Set.Icc a b) := by
    intro t ht
    have ht4 : 4 ≤ t := hx0.trans (ha.trans ht.1)
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact (ContinuousAt.div (continuousAt_const.mul continuousAt_id)
      ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlog0)).continuousWithinAt
  have hbridge := Conjectures.Goldbach.MertensAbelBridge a b E (by linarith) hab hContE
    (fun t ht => hθ t (ha.trans ht.1))
  have ha4 : 4 ≤ a := hx0.trans ha
  have hb4 : 4 ≤ b := ha4.trans hab
  have hlog_ge_one (t : ℝ) (ht : 4 ≤ t) : 1 ≤ Real.log t := by
    have hlt : Real.exp 1 ≤ 4 := by
      have h := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hlt.trans ht)
  have hloga : 1 ≤ Real.log a := hlog_ge_one a ha4
  have hlogb : 1 ≤ Real.log b := hlog_ge_one b hb4
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hEnd1 : E b / (b * Real.log b) ≤ Cθ / (Real.log a) ^ 2 := by
    dsimp [E]
    have hbpos : 0 < b := by linarith
    have h1 : Cθ * b / (Real.log b) ^ 2 / (b * Real.log b) = Cθ / (Real.log b) ^ 3 := by
      field_simp [hbpos.ne', (show Real.log b ≠ 0 by linarith)]
    rw [h1]
    have hpow : (Real.log a) ^ 2 ≤ (Real.log b) ^ 3 := by
      have h2 : (Real.log a) ^ 2 ≤ (Real.log b) ^ 2 := pow_le_pow_left₀ (by linarith) hlogab 2
      have h3 : (Real.log b) ^ 2 ≤ (Real.log b) ^ 3 := by nlinarith
      exact h2.trans h3
    exact div_le_div_of_nonneg_left hCθ.le (by positivity) hpow
  have hEnd2 : E a / (a * Real.log a) ≤ Cθ / (Real.log a) ^ 2 := by
    dsimp [E]
    have hapos : 0 < a := by linarith
    have h1 : Cθ * a / (Real.log a) ^ 2 / (a * Real.log a) = Cθ / (Real.log a) ^ 3 := by
      field_simp [hapos.ne', (show Real.log a ≠ 0 by linarith)]
    rw [h1]
    have hpow : (Real.log a) ^ 2 ≤ (Real.log a) ^ 3 := by nlinarith
    exact div_le_div_of_nonneg_left hCθ.le (by positivity) hpow
  have hInt : (∫ t in a..b, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤
      Cθ / (Real.log a) ^ 2 := by
    let F : ℝ → ℝ := fun t => - Cθ / (Real.log t) ^ 2
    let f' : ℝ → ℝ := fun t => 2 * Cθ / (t * (Real.log t) ^ 3)
    have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hlt : 1 ≤ Real.log t := hlog_ge_one t ht4
      have hln : Real.log t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log t * t⁻¹) t := by
        simpa [pow_one] using (Real.hasDerivAt_log ht0).fun_pow 2
      have hd2 := (hasDerivAt_const t (-Cθ)).div hd1 (pow_ne_zero 2 hln)
      refine hd2.congr_deriv ?_
      dsimp [f']
      field_simp [ht0, hln]
      ring
    have hCont1 : ContinuousOn (fun t => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        (Set.Icc a b) := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hln)
      have hE' := hContE t ht
      have hnum : ContinuousWithinAt (fun x => E x * (Real.log x + 1)) (Set.Icc a b) t :=
        hE'.mul ((Real.continuousAt_log ht0).add continuousAt_const).continuousWithinAt
      have hd : ContinuousWithinAt (fun x => x ^ 2 * (Real.log x) ^ 2) (Set.Icc a b) t :=
        ((continuousAt_id.pow 2).mul ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt
      exact hnum.div hd hden
    have hCont2 : ContinuousOn f' (Set.Icc a b) := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have ht0 : t ≠ 0 := by linarith
      have hln : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 3))
        (mul_ne_zero ht0 (pow_ne_zero 3 hln))).continuousWithinAt
    have hle_pt : ∀ t ∈ Set.Icc a b,
        E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ f' t := by
      intro t ht
      have ht4 : 4 ≤ t := ha4.trans ht.1
      have htpos : 0 < t := by linarith
      have hlt : 1 ≤ Real.log t := hlog_ge_one t ht4
      have hln : 0 < Real.log t := by linarith
      dsimp [E, f']
      have hsimp : Cθ * t / (Real.log t) ^ 2 * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
          Cθ * (Real.log t + 1) / (t * (Real.log t) ^ 4) := by
        field_simp [htpos.ne', hln.ne']
      rw [hsimp]
      have h2 : 2 * Cθ / (t * (Real.log t) ^ 3) = Cθ * (2 * Real.log t) / (t * (Real.log t) ^ 4) := by
        field_simp [htpos.ne', hln.ne']
      rw [h2]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hCθ.le) (by positivity)
    have hmono := intervalIntegral.integral_mono_on hab
      (hCont1.intervalIntegrable_of_Icc (μ := volume) hab)
      (hCont2.intervalIntegrable_of_Icc (μ := volume) hab) hle_pt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hCont2.intervalIntegrable_of_Icc (μ := volume) hab)
    rw [hftc] at hmono
    dsimp [F] at hmono
    have hneg_nonpos : -Cθ / (Real.log b) ^ 2 ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hrew : -Cθ / (Real.log b) ^ 2 - -Cθ / (Real.log a) ^ 2 =
        Cθ / (Real.log a) ^ 2 + (-Cθ / (Real.log b) ^ 2) := by ring
    linarith [hmono, hrew, hneg_nonpos]
  have hsum3 : Cθ / (Real.log a) ^ 2 + Cθ / (Real.log a) ^ 2 + Cθ / (Real.log a) ^ 2 =
      3 * Cθ / (Real.log a) ^ 2 := by ring
  linarith

private lemma sum_inv_sq_tail (m : ℕ) (hm : 2 ≤ m) (S : Finset ℕ)
    (hS : ∀ k ∈ S, m ≤ k) :
    (∑ k ∈ S, (1 : ℝ) / (k : ℝ) ^ 2) ≤ (2 : ℝ) / (m : ℝ) := by
  by_cases hE : S = ∅
  · subst hE
    simp only [Finset.sum_empty]
    positivity
  · let M := S.sup id
    have hsub : S ⊆ Finset.Icc m M := by
      intro k hk
      exact mem_Icc.mpr ⟨hS k hk, Finset.le_sup (f := id) hk⟩
    have htele : ∀ n : ℕ, m ≤ n →
        (∑ k ∈ Finset.Icc m n, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton]
        have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : 1 ≤ m := by omega
          exact Nat.cast_sub this
        rw [hcast]
        have hsub' : (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) =
            (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
          field_simp [hm0.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
          ring
        rw [hsub']
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      | succ k hk ih =>
        have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
            (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          have hsub' : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k : ℝ) + 1) =
              (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp [hk0.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
            ring
          rw [hsub']
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have hMge : m ≤ M := by
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hE
      exact (hS k hk).trans (Finset.le_sup (f := id) hk)
    calc
      (∑ k ∈ S, (1 : ℝ) / (k : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.Icc m M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := htele M hMge
      _ ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith
      _ ≤ (2 : ℝ) / (m : ℝ) := by
          have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
          have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
          rw [div_le_div_iff₀ hm1 hm0]
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
          rw [hcast]
          have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith

private lemma mertens_Ico_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 4 ≤ x0 ∧
      ∀ a b : ℝ, x0 ≤ a → a ≤ b →
        (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
          (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log b / Real.log a) + C / (Real.log a) ^ 2 + 1 / a := by
  obtain ⟨C, hC, x0, hx0, hM⟩ := mertens_Ioc_bound
  refine ⟨C, hC, x0, hx0, ?_⟩
  intro a b ha hab
  have ha4 : 4 ≤ a := hx0.trans ha
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  have hsub : (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) ⊆
      insert ⌊a⌋₊ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
    intro p hp
    obtain ⟨_, hpr, hpa, hpb⟩ := mem_filter.mp hp
    have hfa : ⌊a⌋₊ ≤ p := Nat.floor_le_of_le hpa
    have hfb : p ≤ ⌊b⌋₊ := Nat.le_floor hpb.le
    by_cases heq : p = ⌊a⌋₊
    · subst heq; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hfb⟩, hpr⟩)
  have hsplit : (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1 / a := by
    by_cases hmem : ⌊a⌋₊ ∈ (Finset.range (⌊b⌋₊ + 1)).filter
        (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b)
    · have ha_le : a ≤ (⌊a⌋₊ : ℝ) := (mem_filter.mp hmem).2.2.1
      have hapos : 0 < a := by linarith
      have hinv : (1 : ℝ) / (⌊a⌋₊ : ℝ) ≤ 1 / a :=
        one_div_le_one_div_of_le hapos ha_le
      have hnot : ⌊a⌋₊ ∉ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        simp [mem_filter, mem_Ioc]
      calc
        _ ≤ ∑ p ∈ insert ⌊a⌋₊ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (1 : ℝ) / (⌊a⌋₊ : ℝ) + ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_insert hnot
        _ ≤ _ := by linarith
    · have hsub2 : (Finset.range (⌊b⌋₊ + 1)).filter
          (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b) ⊆
          (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
        intro p hp
        have h1 := hsub hp
        rcases mem_insert.mp h1 with rfl | h2
        · exact False.elim (hmem hp)
        · exact h2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hsub2 (fun _ _ _ => by positivity)
      have ha_nn : (0 : ℝ) ≤ 1 / a := by positivity
      linarith
  have hm := (abs_le.mp (hM a b ha hab)).2
  rw [Real.log_div hlogb.ne' hloga.ne']
  linarith

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun i hi => hf0 i (mem_insert_of_mem hi))
      (fun i hi => hfg i (mem_insert_of_mem hi))
    have h2 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (mem_insert_of_mem hi))
    have h3 : f a ≤ g a := hfg a (mem_insert_self _ _)
    have h4 : 0 ≤ g a := (hf0 a (mem_insert_self _ _)).trans h3
    exact mul_le_mul h3 h1 h2 h4

private lemma one_sub_ge_exp_neg_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-(u + u ^ 2)) ≤ 1 - u := by
  have hx : 0 ≤ u + u ^ 2 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  have hexp : 1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2 ≤ Real.exp (u + u ^ 2) := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hmul : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
    have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
      have hid : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
          (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by ring
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
      have hnn : 0 ≤ (u ^ 2 / 2) * (1 - u - u ^ 2 - u ^ 3) := by
        exact mul_nonneg (by positivity) (by linarith)
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  rw [Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

private lemma mertens_1d_prod_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ z0 : ℝ, 10 ≤ z0 ∧
      ∀ z : ℝ, z0 ≤ z →
        c / Real.log z ≤
          ∏ p ∈ (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < z),
            (1 - (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨C, hC, x0, hx0, hM⟩ := mertens_Ioc_bound
  let x1 : ℝ := max 10 x0
  have hx1_10 : 10 ≤ x1 := le_max_left _ _
  have hx1_x0 : x0 ≤ x1 := le_max_right _ _
  have hlogx1 : 0 < Real.log x1 := Real.log_pos (by linarith)
  let K : ℝ := (∑ p ∈ (Finset.Icc 3 ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
    C / (Real.log x1) ^ 2 + 1
  refine ⟨Real.log x1 * Real.exp (-K), by positivity, x1 + 1, by linarith, ?_⟩
  intro z hz
  have hz_ge : x1 ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  let S := (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < z)
  have hterm_ge : ∀ p ∈ S, Real.exp (-((1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤
      1 - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp3 : 3 ≤ p := by have := (mem_filter.mp hp).2.2.1; omega
    have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hu0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hu1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hsq : ((1 : ℝ) / (p : ℝ)) ^ 2 = 1 / (p : ℝ) ^ 2 := by ring
    rw [← hsq]
    exact one_sub_ge_exp_neg_quad hu0 hu1
  have hprod_S : Real.exp (-(∑ p ∈ S, ((1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2))) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod_nonneg (fun p _ => (Real.exp_pos _).le) hterm_ge
  have hsum_inv_p : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.Icc 3 ⌊x1⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (Real.log (Real.log z) - Real.log (Real.log x1)) + C / (Real.log x1) ^ 2 := by
    have hsub : S ⊆ (Finset.Icc 3 ⌊x1⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊x1⌋₊ ⌊z⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨_, hpr, hp2, hpz⟩ := mem_filter.mp hp
      have hp_le : p ≤ ⌊z⌋₊ := Nat.le_floor hpz.le
      by_cases hpx : p ≤ ⌊x1⌋₊
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpx⟩, hpr⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hp_le⟩, hpr⟩)
    have hdisj : Disjoint ((Finset.Icc 3 ⌊x1⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊x1⌋₊ ⌊z⌋₊).filter Nat.Prime) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have a1 := (mem_Icc.mp (mem_filter.mp h1).1).2
      have a2 := (mem_Ioc.mp (mem_filter.mp h2).1).1
      omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_union hdisj] at h1
    have h2 := (abs_le.mp (hM x1 z hx1_x0 hz_ge)).2
    linarith
  have hsum_sq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
    have htail := sum_inv_sq_tail 3 (by decide) S (fun p hp => by
      have := (mem_filter.mp hp).2.2.1; omega)
    have h2 : (2 : ℝ) / (3 : ℝ) ≤ 1 := by norm_num
    linarith
  have hsum_tot : (∑ p ∈ S, ((1 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2)) ≤
      K + (Real.log (Real.log z) - Real.log (Real.log x1)) := by
    rw [Finset.sum_add_distrib]
    dsimp [K]
    linarith [hsum_inv_p, hsum_sq]
  have hexp_eval : Real.exp (-(K + (Real.log (Real.log z) - Real.log (Real.log x1)))) =
      Real.log x1 * Real.exp (-K) / Real.log z := by
    have hrewrite : -(K + (Real.log (Real.log z) - Real.log (Real.log x1))) =
        (-K) + Real.log (Real.log x1) - Real.log (Real.log z) := by ring
    rw [hrewrite, Real.exp_sub, Real.exp_add, Real.exp_log hlogx1, Real.exp_log hlogz]
    ring
  have hlow := (Real.exp_le_exp.mpr (neg_le_neg hsum_tot)).trans hprod_S
  rw [hexp_eval] at hlow
  exact hlow

private lemma small_primes_sum_bound_1d (CM xM : ℝ) (hCM : 0 < CM) (hxM : 4 ≤ xM)
    (hMert : ∀ a b : ℝ, xM ≤ a → a ≤ b →
      (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
        (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + CM / (Real.log a) ^ 2 + 1 / a) :
    ∃ Csm : ℝ, 0 < Csm ∧ ∀ w : ℝ, xM + 1 ≤ w →
      (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < w),
        (2 : ℝ) / (p : ℝ)) ≤ Csm + 2 * Real.log (Real.log w) := by
  let Cbase : ℝ := 2 * (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
    2 * CM / (Real.log xM) ^ 2 + 2 / xM + 2 * |Real.log (Real.log xM)| + 1
  refine ⟨Cbase, by dsimp [Cbase]; positivity, ?_⟩
  intro w hw
  have hlogxM : 0 < Real.log xM := Real.log_pos (by linarith)
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hsub : (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < w) ⊆
      (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∪
      (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w) := by
    intro p hp
    obtain ⟨hr, hpr, _, hpw⟩ := mem_filter.mp hp
    by_cases hpx : (p : ℝ) < xM
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by
        have : p ≤ ⌊xM⌋₊ := Nat.le_floor hpx.le; omega), hpr⟩)
    · push Not at hpx
      exact mem_union_right _ (mem_filter.mpr ⟨hr, hpr, hpx, hpw⟩)
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (2 : ℝ) / (p : ℝ))
    hsub (fun _ _ _ => by positivity)
  have h2 : (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∪
      (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (2 : ℝ) / (p : ℝ)) ≤
    (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) +
    (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (2 : ℝ) / (p : ℝ)) := by
    have hun := Finset.sum_union_inter
      (s₁ := (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime)
      (s₂ := (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w))
      (f := fun p : ℕ => (2 : ℝ) / (p : ℝ))
    have hint_nn : 0 ≤ ∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime ∩
        (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (2 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hfac1 : (∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (2 : ℝ) / (p : ℝ)) =
      2 * ∑ p ∈ (Finset.range (⌊xM⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hfac2 : (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
      (2 : ℝ) / (p : ℝ)) =
      2 * ∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ xM ≤ (p : ℝ) ∧ (p : ℝ) < w),
        (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hm := hMert xM w le_rfl (by linarith)
  rw [Real.log_div hlogw.ne' hlogxM.ne'] at hm
  have habs := neg_abs_le (Real.log (Real.log xM))
  have hmul2 : 2 * (Real.log (Real.log w) - Real.log (Real.log xM) + CM / (Real.log xM) ^ 2 + 1 / xM) =
      2 * Real.log (Real.log w) - 2 * Real.log (Real.log xM) + 2 * CM / (Real.log xM) ^ 2 + 2 / xM := by
    ring
  dsimp [Cbase]
  linarith [h1, h2, hfac1, hfac2, hm, habs, hmul2]

private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ 2 else 1

private noncomputable def twinConst : ℝ := ∏' p : ℕ, twinFactor p

private lemma twinFactor_bounds (p : ℕ) :
    0 < twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hinv : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq
    have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  · norm_num

private lemma summable_log_twinFactor :
    Summable (fun p : ℕ => Real.log (twinFactor p)) := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (((p : ℝ) ^ 2)⁻¹)) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 8
  refine hdom.of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs]
  unfold twinFactor
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    let u : ℝ := (1 : ℝ) / ((p : ℝ) - 1) ^ 2
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 / 2 := by
      dsimp [u]
      exact (one_div_le_one_div_of_le (by norm_num) hsq).trans (by norm_num)
    have hexp1 : Real.exp (-(2 * u)) ≤ 1 - u := by
      have hquad : u + u ^ 2 ≤ 2 * u := by nlinarith
      exact (Real.exp_le_exp.mpr (neg_le_neg hquad)).trans (one_sub_ge_exp_neg_quad hu0 hu1)
    have hlog_ge : -(2 * u) ≤ Real.log (1 - u) := by
      have hpos : 0 < 1 - u := by linarith
      exact (Real.le_log_iff_exp_le hpos).mpr hexp1
    have hlog_le : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have habs : |Real.log (1 - u)| ≤ 2 * u := by
      rw [abs_of_nonpos hlog_le]
      linarith
    have hu_le : 2 * u ≤ (8 : ℝ) * (((p : ℝ) ^ 2)⁻¹) := by
      dsimp [u]
      rw [← one_div, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact habs.trans hu_le
  · rw [Real.log_one, abs_zero]
    positivity

private lemma twinConst_pos_and_le_prod (S : Finset ℕ) :
    0 < twinConst ∧ twinConst ≤ ∏ p ∈ S, twinFactor p := by
  have hsum : Summable (fun p : ℕ => Real.log (twinFactor p)) := summable_log_twinFactor
  have hhas_prod : HasProd twinFactor (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := by
    have h := hsum.hasSum.rexp
    convert h using 1
    ext p
    exact (Real.exp_log (twinFactor_bounds p).1).symm
  have htprod_eq : twinConst = Real.exp (∑' p : ℕ, Real.log (twinFactor p)) :=
    hhas_prod.tprod_eq
  refine ⟨by rw [htprod_eq]; exact Real.exp_pos _, ?_⟩
  have hfin_eq : (∏ p ∈ S, twinFactor p) = Real.exp (∑ p ∈ S, Real.log (twinFactor p)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => (Real.exp_log (twinFactor_bounds p).1).symm
  rw [htprod_eq, hfin_eq]
  apply Real.exp_le_exp.mpr
  have hneg := hsum.neg.sum_le_tsum S (fun p _ =>
    neg_nonneg.mpr (Real.log_nonpos (twinFactor_bounds p).1.le (twinFactor_bounds p).2))
  rw [Finset.sum_neg_distrib, tsum_neg] at hneg
  linarith

end MertensAndTwinConst

/-! ### Section 2: Arithmetic density gTot and Euler product comparison -/

section DensityAndEuler

private noncomputable def gTot (d : ℕ) : ℝ :=
  (1 : ℝ) / (d.totient : ℝ)

private lemma gTot_one : gTot 1 = 1 := by
  simp [gTot]

private lemma gTot_mul {a b : ℕ} (hab : a.Coprime b) :
    gTot (a * b) = gTot a * gTot b := by
  unfold gTot
  rw [Nat.totient_mul hab]
  push_cast
  ring

private lemma gTot_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    gTot (∏ p ∈ s, p) = ∏ p ∈ s, gTot p := by
  induction s using Finset.induction_on with
  | empty => simp [gTot_one]
  | insert p s hps ih =>
    have hp : Nat.Prime p := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp (hs' q hq)).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, gTot_mul hcop, ih hs']

private lemma gTot_prime {p : ℕ} (hp : Nat.Prime p) :
    gTot p = (1 : ℝ) / ((p : ℝ) - 1) := by
  unfold gTot
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

private lemma gTot_prime_bounds {p : ℕ} (hp : Nat.Prime p) (hp3 : 2 < p) :
    0 ≤ gTot p ∧ gTot p ≤ 1 / 2 ∧ gTot p ≤ (2 : ℝ) / (p : ℝ) ∧
    gTot p + 2 * (gTot p) ^ 2 ≤ (1 : ℝ) / (p : ℝ) + 10 / (p : ℝ) ^ 2 := by
  rw [gTot_prime hp]
  have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hp1 (by norm_num)]; linarith
  · rw [div_le_div_iff₀ hp1 hp0]; linarith
  · have h1 : (1 : ℝ) / ((p : ℝ) - 1) + 2 * ((1 : ℝ) / ((p : ℝ) - 1)) ^ 2 =
        ((p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [hp1.ne']
      ring
    have h2 : (1 : ℝ) / (p : ℝ) + 10 / (p : ℝ) ^ 2 = ((p : ℝ) + 10) / (p : ℝ) ^ 2 := by
      field_simp [hp0.ne']
    rw [h1, h2, div_le_div_iff₀ (pow_pos hp1 2) (pow_pos hp0 2)]
    nlinarith

private lemma singular_factor_ge_one (N : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have h1 : (1 : ℝ) = ∏ _p ∈ N.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
  rw [h1]
  refine prod_le_prod_nonneg (fun _ _ => by norm_num) fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2; omega)
  exact (one_le_div (by linarith)).mpr (by linarith)

private lemma large_prime_factors_card_le_nine {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.filter (fun p => 2 < p ∧ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊ < p)).card ≤ 9 := by
  let z0 : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
  let Q : Finset ℕ := N.primeFactors.filter (fun p => 2 < p ∧ z0 < p)
  change Q.card ≤ 9
  by_contra hgt
  push Not at hgt
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q0, hq0⟩ := hQne
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Real.one_le_rpow hN1 (by norm_num)
  have hlt_each : ∀ p ∈ Q, (N : ℝ) ^ (1 / 10 : ℝ) < (p : ℝ) := by
    intro p hp
    have hzp : z0 < p := (mem_filter.mp hp).2.2
    have hlt1 : (N : ℝ) ^ (1 / 10 : ℝ) < (z0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle2 : (z0 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show z0 + 1 ≤ p by omega)
    linarith
  have hprod_gt : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q.card < ∏ p ∈ Q, (p : ℝ) := by
    have hconst : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q.card = ∏ _p ∈ Q, (N : ℝ) ^ (1 / 10 : ℝ) := by
      simp
    rw [hconst, ← Finset.mul_prod_erase Q (fun _ => (N : ℝ) ^ (1 / 10 : ℝ)) hq0,
      ← Finset.mul_prod_erase Q (fun p : ℕ => (p : ℝ)) hq0]
    have hlt0 : (N : ℝ) ^ (1 / 10 : ℝ) < (q0 : ℝ) := hlt_each q0 hq0
    have hle_rest : (∏ _p ∈ Q.erase q0, (N : ℝ) ^ (1 / 10 : ℝ)) ≤ ∏ p ∈ Q.erase q0, (p : ℝ) :=
      prod_le_prod_nonneg (fun _ _ => by positivity)
        (fun p hp => (hlt_each p (Finset.mem_of_mem_erase hp)).le)
    have hpos_rest : 0 < ∏ _p ∈ Q.erase q0, (N : ℝ) ^ (1 / 10 : ℝ) :=
      Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hNpos _
    have hpos_q0 : 0 < (q0 : ℝ) := lt_trans (Real.rpow_pos_of_pos hNpos _) hlt0
    calc
      (N : ℝ) ^ (1 / 10 : ℝ) * ∏ _p ∈ Q.erase q0, (N : ℝ) ^ (1 / 10 : ℝ)
        < (q0 : ℝ) * ∏ _p ∈ Q.erase q0, (N : ℝ) ^ (1 / 10 : ℝ) :=
          mul_lt_mul_of_pos_right hlt0 hpos_rest
      _ ≤ (q0 : ℝ) * ∏ p ∈ Q.erase q0, (p : ℝ) :=
          mul_le_mul_of_nonneg_left hle_rest hpos_q0.le
  have hpow_ge : (N : ℝ) ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ Q.card := by
    have h10 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    nth_rw 1 [← h10]
    exact pow_le_pow_right₀ hrpow_ge1 (by omega : 10 ≤ Q.card)
  have hprod_le : (∏ p ∈ Q, (p : ℝ)) ≤ (N : ℝ) := by
    have hdvd : (∏ p ∈ Q, p) ∣ N :=
      (Finset.prod_dvd_prod_of_subset Q N.primeFactors id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd N)
    have hle : (∏ p ∈ Q, p) ≤ N := Nat.le_of_dvd (by omega) hdvd
    have hcast : ((∏ p ∈ Q, p : ℕ) : ℝ) = ∏ p ∈ Q, (p : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hle
  linarith

private lemma V_Pall_lower {N : ℕ} (hN : 1 ≤ N) :
    let z0 : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
    let P_odd : Finset ℕ := (Finset.range (z0 + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
    let Pall : Finset ℕ := P_odd.filter (fun p => ¬ p ∣ N)
    (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * twinConst *
      ((∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / 512) ≤
      ∏ p ∈ Pall, (1 - gTot p) := by
  intro z0 P_odd Pall
  let P_div : Finset ℕ := P_odd.filter (fun p => p ∣ N)
  let Q_big : Finset ℕ := N.primeFactors.filter (fun p => 2 < p ∧ z0 < p)
  have hdisj_odd : Disjoint Pall P_div := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion_odd : Pall ∪ P_div = P_odd := by
    ext p
    simp only [Pall, P_div, mem_union, mem_filter]
    tauto
  have hodd_split : (∏ p ∈ P_odd, (1 - gTot p)) =
      (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ P_odd, twinFactor p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨_, hpr, hp2⟩ := mem_filter.mp hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [gTot_prime hpr, twinFactor, ite_eq_left ⟨hpr, hp2⟩]
    field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
    ring
  have hinv_div : (∏ p ∈ P_div, (1 - gTot p)) *
      (∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpo := (mem_filter.mp hp).1
    obtain ⟨_, hpr, hp2⟩ := mem_filter.mp hpo
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    rw [gTot_prime hpr]
    field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith), (show (p : ℝ) - 2 ≠ 0 by linarith)]
    ring
  have hexact : (∏ p ∈ Pall, (1 - gTot p)) =
      (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ P_odd, twinFactor p) *
      (∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have h1 : (∏ p ∈ P_odd, (1 - gTot p)) =
        (∏ p ∈ Pall, (1 - gTot p)) * (∏ p ∈ P_div, (1 - gTot p)) := by
      rw [← hunion_odd, Finset.prod_union hdisj_odd]
    calc
      (∏ p ∈ Pall, (1 - gTot p))
        = (∏ p ∈ Pall, (1 - gTot p)) *
            ((∏ p ∈ P_div, (1 - gTot p)) * (∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
            rw [hinv_div, mul_one]
      _ = ((∏ p ∈ Pall, (1 - gTot p)) * (∏ p ∈ P_div, (1 - gTot p))) *
            (∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by ring
      _ = (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ P_odd, twinFactor p) *
            (∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by rw [← h1, hodd_split]
  have hPdiv_eq : P_div = N.primeFactors.filter (fun p => 2 < p ∧ p ≤ z0) := by
    ext p
    simp only [P_div, P_odd, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hlt, hpr, hp2⟩, hdvd⟩
      exact ⟨⟨hpr, hdvd, by omega⟩, hp2, by omega⟩
    · rintro ⟨⟨hpr, hdvd, _⟩, hp2, hle⟩
      exact ⟨⟨by omega, hpr, hp2⟩, hdvd⟩
  have hdisj_pf : Disjoint P_div Q_big := by
    rw [hPdiv_eq]
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have a1 := (mem_filter.mp h1).2.2
    have a2 := (mem_filter.mp h2).2.2
    omega
  have hunion_pf : P_div ∪ Q_big = N.primeFactors.filter (fun p => 2 < p) := by
    rw [hPdiv_eq]
    ext p
    simp only [Q_big, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : p ≤ z0
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  have hQ_prod : (∏ p ∈ Q_big, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 512 := by
    have h1 : (∏ p ∈ Q_big, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ ∏ _p ∈ Q_big, (2 : ℝ) := by
      refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2.1; omega)
        exact div_nonneg (by linarith) (by linarith)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2.1; omega)
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : (∏ _p ∈ Q_big, (2 : ℝ)) = (2 : ℝ) ^ Q_big.card := by simp
    have h3 : Q_big.card ≤ 9 := large_prime_factors_card_le_nine hN
    have h4 : (2 : ℝ) ^ Q_big.card ≤ (2 : ℝ) ^ 9 := pow_le_pow_right₀ (by norm_num) h3
    norm_num at h4
    exact h1.trans (h2.symm ▸ h4)
  have hdiv_ge : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / 512 ≤
      ∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [← hunion_pf, Finset.prod_union hdisj_pf, div_le_iff₀ (by norm_num)]
    have hnn : 0 ≤ ∏ p ∈ P_div, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp (mem_filter.mp hp).1).2.2; omega)
      exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_left hQ_prod hnn
  have hM_nn : 0 ≤ ∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2.2; omega)
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have htC := twinConst_pos_and_le_prod P_odd
  have hS_nn : 0 ≤ (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / 512 := by
    have := singular_factor_ge_one N
    linarith
  rw [hexact]
  have h12 : (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * twinConst ≤
      (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * (∏ p ∈ P_odd, twinFactor p) :=
    mul_le_mul_of_nonneg_left htC.2 hM_nn
  exact mul_le_mul h12 hdiv_ge hS_nn (mul_nonneg hM_nn (htC.1.le.trans htC.2))

end DensityAndEuler

/-! ### Section 3: Pure Bonferroni, Cumulative Brun with Telescoping Tilt, and Combining Identity -/

section SieveWeights

private noncomputable def elemSym (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ s.powersetCard m, ∏ p ∈ u, g p

private noncomputable def truncSum (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * elemSym s g j

private lemma elemSym_zero (s : Finset ℕ) (g : ℕ → ℝ) : elemSym s g 0 = 1 := by
  simp [elemSym]

private lemma elemSym_empty_succ (g : ℕ → ℝ) (m : ℕ) : elemSym ∅ g (m + 1) = 0 := by
  have h : (∅ : Finset ℕ).powersetCard (m + 1) = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp
  simp [elemSym, h]

private lemma elemSym_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (m : ℕ) :
    elemSym (insert a s) g (m + 1) = elemSym s g (m + 1) + g a * elemSym s g m := by
  unfold elemSym
  rw [Finset.powersetCard_succ_insert ha]
  have hdis : Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    exact ha ((Finset.mem_powersetCard.mp hu).1 (mem_insert_self a v))
  rw [Finset.sum_union hdis, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hau]
  · intro u hu v hv huv
    have hau : a ∉ u := fun h => ha ((Finset.mem_powersetCard.mp hu).1 h)
    have hav : a ∉ v := fun h => ha ((Finset.mem_powersetCard.mp hv).1 h)
    have he := congrArg (fun t : Finset ℕ => t.erase a) huv
    simpa [Finset.erase_insert hau, Finset.erase_insert hav] using he

private lemma truncSum_zero (s : Finset ℕ) (g : ℕ → ℝ) : truncSum s g 0 = 1 := by
  simp [truncSum, elemSym_zero]

private lemma truncSum_empty (g : ℕ → ℝ) (m : ℕ) : truncSum ∅ g m = 1 := by
  induction m with
  | zero => exact truncSum_zero ∅ g
  | succ m ih =>
    simp only [truncSum, Finset.sum_range_succ, elemSym_empty_succ, mul_zero, add_zero] at ih ⊢
    exact ih

private lemma truncSum_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (m : ℕ) :
    truncSum (insert a s) g (m + 1) = truncSum s g (m + 1) - g a * truncSum s g m := by
  have hsucc (t : Finset ℕ) (j : ℕ) :
      truncSum t g (j + 1) = truncSum t g j + (-1 : ℝ) ^ (j + 1) * elemSym t g (j + 1) := by
    simp [truncSum, Finset.sum_range_succ]
  induction m with
  | zero =>
    rw [hsucc, hsucc, elemSym_insert ha]
    simp only [truncSum_zero, elemSym_zero, zero_add, pow_one, neg_one_mul, mul_one]
    ring
  | succ m ih =>
    rw [hsucc (insert a s), ih, elemSym_insert ha g (m + 1), hsucc s (m + 1), hsucc s m,
      pow_succ, pow_succ]
    ring

private lemma elemSym_nonneg (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p) (m : ℕ) :
    0 ≤ elemSym s g m :=
  Finset.sum_nonneg fun _ hu =>
    Finset.prod_nonneg fun p hp => hg p ((Finset.mem_powersetCard.mp hu).1 hp)

private lemma prod_one_sub_mem_unit (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ (∏ p ∈ s, (1 - g p)) ∧ (∏ p ∈ s, (1 - g p)) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    have hp := ih hgs
    rw [Finset.prod_insert ha]
    refine ⟨mul_nonneg (by linarith) hp.1, ?_⟩
    nlinarith

private lemma one_sub_prod_le_elemSym_one (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) :
    1 - (∏ p ∈ s, (1 - g p)) ≤ elemSym s g 1 := by
  induction s using Finset.induction_on with
  | empty => simp [elemSym_empty_succ]
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    have hp := prod_one_sub_mem_unit s g hgs
    have hh := ih hgs
    rw [Finset.prod_insert ha, elemSym_insert ha]
    simp only [elemSym_zero, mul_one]
    nlinarith

private lemma bonferroni_ineq (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1) (m : ℕ) :
    0 ≤ (-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p)) ∧
      (-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p)) ≤ elemSym s g (m + 1) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [truncSum_empty, Finset.prod_empty, sub_self, mul_zero, elemSym_empty_succ]
    exact ⟨le_rfl, le_rfl⟩
  | insert a s ha ih =>
    have hga := hg a (mem_insert_self a s)
    have hgs : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (mem_insert_of_mem hp)
    cases m with
    | zero =>
      rw [truncSum_zero, pow_zero, one_mul]
      have hp := prod_one_sub_mem_unit (insert a s) g hg
      exact ⟨by linarith, one_sub_prod_le_elemSym_one (insert a s) g hg⟩
    | succ m =>
      rw [truncSum_insert ha, Finset.prod_insert ha, elemSym_insert ha]
      have h1 := ih hgs (m + 1)
      have h2 := ih hgs m
      have hid : (-1 : ℝ) ^ (m + 1) *
          (truncSum s g (m + 1) - g a * truncSum s g m - (1 - g a) * ∏ p ∈ s, (1 - g p)) =
          (-1 : ℝ) ^ (m + 1) * (truncSum s g (m + 1) - ∏ p ∈ s, (1 - g p)) +
          g a * ((-1 : ℝ) ^ m * (truncSum s g m - ∏ p ∈ s, (1 - g p))) := by
        rw [pow_succ]
        ring
      rw [hid]
      constructor
      · exact add_nonneg h1.1 (mul_nonneg hga.1 h2.1)
      · exact add_le_add h1.2 (mul_le_mul_of_nonneg_left h2.2 hga.1)

private lemma truncSum_eq_powerset_filter (s : Finset ℕ) (g : ℕ → ℝ) (m : ℕ) :
    truncSum s g m =
      ∑ u ∈ s.powerset.filter (fun u => u.card ≤ m), (-1 : ℝ) ^ u.card * ∏ p ∈ u, g p := by
  have hbi : s.powerset.filter (fun u => u.card ≤ m) =
      (Finset.range (m + 1)).biUnion (fun j => s.powersetCard j) := by
    ext u
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hu, hle⟩
      exact ⟨u.card, by omega, hu, rfl⟩
    · rintro ⟨j, hj, hu, rfl⟩
      exact ⟨hu, by omega⟩
  rw [hbi, Finset.sum_biUnion]
  · unfold truncSum elemSym
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_powersetCard.mp hu).2]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    have c1 := (Finset.mem_powersetCard.mp hu1).2
    have c2 := (Finset.mem_powersetCard.mp hu2).2
    exact hij (c1.symm.trans c2)

private lemma elemSym_le_pow_div_fact (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p) (k : ℕ) :
    elemSym s g k ≤ (∑ p ∈ s, g p) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    simp [elemSym_zero]
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) ≤ (∑ p ∈ s, g p) * elemSym s g k := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) =
          ∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q := by
        unfold elemSym
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hu).2]
      have hswap : (∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q) =
          ∑ p ∈ s, g p * ∑ t ∈ (s.erase p).powersetCard k, ∏ q ∈ t, g q := by
        have h1 : (∑ u ∈ s.powersetCard (k + 1), ∑ _p ∈ u, ∏ q ∈ u, g q) =
            ∑ u ∈ s.powersetCard (k + 1), ∑ p ∈ s, if p ∈ u then ∏ q ∈ u, g q else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext p
          simp only [mem_filter]
          exact ⟨fun hp => ⟨(Finset.mem_powersetCard.mp hu).1 hp, hp⟩, fun h => h.2⟩
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun u _ => u.erase p) ?_ ?_ ?_ ?_
        · intro u hu
          obtain ⟨hu_pc, hpu⟩ := mem_filter.mp hu
          obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu_pc
          refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hus, ?_⟩
          rw [Finset.card_erase_of_mem hpu, huc]
          omega
        · intro u1 hu1 u2 hu2 heq
          have hp1 := (mem_filter.mp hu1).2
          have hp2 := (mem_filter.mp hu2).2
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
        · intro t ht
          obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
          have hpt : p ∉ t := fun h => (Finset.mem_erase.mp (hts h)).1 rfl
          refine ⟨insert p t, mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            mem_insert_self p t⟩, Finset.erase_insert hpt⟩
          · intro q hq
            rcases mem_insert.mp hq with rfl | hqt
            · exact hp
            · exact Finset.mem_of_mem_erase (hts hqt)
          · rw [Finset.card_insert_of_notMem hpt, htc]
        · intro u hu
          have hpu := (mem_filter.mp hu).2
          rw [Finset.mul_prod_erase u g hpu]
      rw [hlhs, hswap, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hg p hp)
      have hsub : (s.erase p).powersetCard k ⊆ s.powersetCard k :=
        Finset.powersetCard_mono (Finset.erase_subset p s)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun u hu _ => Finset.prod_nonneg fun q hq => hg q ((Finset.mem_powersetCard.mp hu).1 hq))
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac : ((k + 1).factorial : ℝ) = (k.factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, ← div_div, le_div_iff₀' hkpos]
    have hsum_nn : 0 ≤ ∑ p ∈ s, g p := Finset.sum_nonneg hg
    have hmul := mul_le_mul_of_nonneg_left ih hsum_nn
    calc
      ((k + 1 : ℕ) : ℝ) * elemSym s g (k + 1) ≤ (∑ p ∈ s, g p) * elemSym s g k := hstep
      _ ≤ (∑ p ∈ s, g p) * ((∑ p ∈ s, g p) ^ k / (k.factorial : ℝ)) := hmul
      _ = (∑ p ∈ s, g p) ^ (k + 1) / (k.factorial : ℝ) := by rw [pow_succ']; ring

/-! #### Cumulative Brun sieve on R ordered prime blocks -/

private def blockUnion (B : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range k).biUnion B

private def chiBrun (R : ℕ) (B : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ R → (s ∩ blockUnion B k).card ≤ 2 * k - 1

private def isBrunBd (R : ℕ) (B : ℕ → Finset ℕ) (s : Finset ℕ) : Prop :=
  ∃ hne : s.Nonempty, ¬ chiBrun R B s ∧ chiBrun R B (s.erase (s.min' hne))

private lemma blockUnion_mono (B : ℕ → Finset ℕ) {k1 k2 : ℕ} (hk : k1 ≤ k2) :
    blockUnion B k1 ⊆ blockUnion B k2 := by
  intro p hp
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨j, mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) hk), hpj⟩

private lemma blockUnion_succ (B : ℕ → Finset ℕ) (k : ℕ) :
    blockUnion B (k + 1) = blockUnion B k ∪ B k := by
  unfold blockUnion
  rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

private lemma blockUnion_disjoint_block {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {k : ℕ} (hk : k < R) :
    Disjoint (blockUnion B k) (B k) := by
  refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
  obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hp1
  have hlt := hord j k (mem_range.mp hj) hk p hpj p hp2
  exact lt_irrefl p hlt

private lemma blockUnion_upward_closed {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {k : ℕ} (_hkR : k ≤ R) {p q : ℕ} (hp : p ∈ blockUnion B R) (hq : q ∈ blockUnion B k)
    (hqp : q ≤ p) : p ∈ blockUnion B k := by
  obtain ⟨j1, hj1, hp1⟩ := mem_biUnion.mp hp
  obtain ⟨j2, hj2, hq2⟩ := mem_biUnion.mp hq
  have hj1R : j1 < R := mem_range.mp hj1
  have hj2k : j2 < k := mem_range.mp hj2
  by_contra hnot
  have hj_lt : j2 < j1 := by
    by_contra hle
    push Not at hle
    exact hnot (mem_biUnion.mpr ⟨j1, mem_range.mpr (lt_of_le_of_lt hle hj2k), hp1⟩)
  have hlt := hord j2 j1 hj_lt hj1R q hq2 p hp1
  omega

private lemma chiBrun_subset {R : ℕ} {B : ℕ → Finset ℕ} {t s : Finset ℕ}
    (hts : t ⊆ s) (hs : chiBrun R B s) : chiBrun R B t := by
  intro k hk1 hkR
  exact (Finset.card_le_card (Finset.inter_subset_inter_right hts)).trans (hs k hk1 hkR)

private lemma chiBrun_insert_min_even {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {s : Finset ℕ} {q : ℕ} (hsR : s ⊆ blockUnion B R)
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q < p) (hs : chiBrun R B s) (heven : Even s.card) :
    chiBrun R B (insert q s) := by
  intro k hk1 hkR
  by_cases h2k : 2 * k ≤ s.card
  · have hlt : (s ∩ blockUnion B k).card < s.card := lt_of_le_of_lt (hs k hk1 hkR) (by omega)
    have hne : (s \ (s ∩ blockUnion B k)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : s ⊆ s ∩ blockUnion B k := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp⟩ := hne
    have hps : p ∈ s := (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ blockUnion B k := fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hps, h⟩)
    have hqnot : q ∉ blockUnion B k := fun hq =>
      hpnot (blockUnion_upward_closed hord hkR (hsR hps) hq (hqmin p hps).le)
    have hinter : insert q s ∩ blockUnion B k = s ∩ blockUnion B k := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxk⟩
        · exact False.elim (hqnot hxk)
        · exact ⟨hx, hxk⟩
      · rintro ⟨hx, hxk⟩
        exact ⟨Or.inr hx, hxk⟩
    rw [hinter]
    exact hs k hk1 hkR
  · obtain ⟨m, hm⟩ := heven
    have hle : (insert q s ∩ blockUnion B k).card ≤ (insert q s).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_insert_of_notMem hqs] at hle
    omega

private lemma isBrunBd_spec {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {s : Finset ℕ} (hsR : s ⊆ blockUnion B R) (hbd : isBrunBd R B s) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ R ∧ s.card = 2 * m ∧ s ⊆ blockUnion B m ∧
      (∀ k, 1 ≤ k → k < m → (s ∩ blockUnion B k).card ≤ 2 * k - 1) := by
  obtain ⟨hne, hnot, herase⟩ := hbd
  let q := s.min' hne
  let t := s.erase q
  have hqs : q ∈ s := Finset.min'_mem s hne
  have hqt : q ∉ t := Finset.notMem_erase q s
  have hins : insert q t = s := Finset.insert_erase hqs
  have hqmin : ∀ p ∈ t, q < p := by
    intro p hp
    have hps : p ∈ s := Finset.mem_of_mem_erase hp
    have hne' : p ≠ q := (Finset.mem_erase.mp hp).1
    exact lt_of_le_of_ne (Finset.min'_le s p hps) hne'.symm
  have htR : t ⊆ blockUnion B R := (Finset.erase_subset q s).trans hsR
  have hodd : ¬ Even t.card := by
    intro heven
    have hchi := chiBrun_insert_min_even hord htR hqt hqmin herase heven
    rw [hins] at hchi
    exact hnot hchi
  have hcard_s : s.card = t.card + 1 := by
    rw [← hins, Finset.card_insert_of_notMem hqt]
  have heven_s : Even s.card := by
    rw [hcard_s, Nat.even_add_one]
    exact hodd
  obtain ⟨m, hm⟩ := heven_s
  have hm1 : 1 ≤ m := by
    have : 0 < s.card := Finset.card_pos.mpr hne
    omega
  have hcard_eq : s.card = 2 * m := by omega
  have hsmall_k : ∀ k, 1 ≤ k → k < m → (s ∩ blockUnion B k).card ≤ 2 * k - 1 := by
    intro k hk1 hkm
    by_cases hkR : k ≤ R
    · have h2k : 2 * k ≤ t.card := by omega
      have hlt : (t ∩ blockUnion B k).card < t.card :=
        lt_of_le_of_lt (herase k hk1 hkR) (by omega)
      have hne' : (t \ (t ∩ blockUnion B k)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : t ⊆ t ∩ blockUnion B k := Finset.sdiff_eq_empty_iff_subset.mp hempty
        have := Finset.card_le_card hsub
        omega
      obtain ⟨p, hp⟩ := hne'
      have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
      have hpnot : p ∉ blockUnion B k :=
        fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hpt, h⟩)
      have hqnot : q ∉ blockUnion B k := fun hq =>
        hpnot (blockUnion_upward_closed hord hkR (htR hpt) hq (hqmin p hpt).le)
      have hinter : s ∩ blockUnion B k = t ∩ blockUnion B k := by
        rw [← hins]
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxk⟩
          · exact False.elim (hqnot hxk)
          · exact ⟨hx, hxk⟩
        · rintro ⟨hx, hxk⟩
          exact ⟨Or.inr hx, hxk⟩
      rw [hinter]
      exact herase k hk1 hkR
    · exfalso
      apply hnot
      intro j hj1 hjR
      have h2j : 2 * j ≤ t.card := by omega
      have hlt : (t ∩ blockUnion B j).card < t.card :=
        lt_of_le_of_lt (herase j hj1 hjR) (by omega)
      have hne' : (t \ (t ∩ blockUnion B j)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have hsub : t ⊆ t ∩ blockUnion B j := Finset.sdiff_eq_empty_iff_subset.mp hempty
        have := Finset.card_le_card hsub
        omega
      obtain ⟨p, hp⟩ := hne'
      have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
      have hpnot : p ∉ blockUnion B j :=
        fun h => (Finset.mem_sdiff.mp hp).2 (mem_inter.mpr ⟨hpt, h⟩)
      have hqnot : q ∉ blockUnion B j := fun hq =>
        hpnot (blockUnion_upward_closed hord hjR (htR hpt) hq (hqmin p hpt).le)
      have hinter : s ∩ blockUnion B j = t ∩ blockUnion B j := by
        rw [← hins]
        ext x
        simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxj⟩
          · exact False.elim (hqnot hxj)
          · exact ⟨hx, hxj⟩
        · rintro ⟨hx, hxj⟩
          exact ⟨Or.inr hx, hxj⟩
      rw [hinter]
      exact herase j hj1 hjR
  have hmR : m ≤ R := by
    by_contra hgt
    push Not at hgt
    apply hnot
    intro k hk1 hkR
    exact hsmall_k k hk1 (lt_of_le_of_lt hkR hgt)
  have hfail_m : 2 * m ≤ (s ∩ blockUnion B m).card := by
    by_contra hle
    push Not at hle
    apply hnot
    intro k hk1 hkR
    by_cases hkm : k < m
    · exact hsmall_k k hk1 hkm
    · by_cases hkeq : k = m
      · subst hkeq; omega
      · have hle_card : (s ∩ blockUnion B k).card ≤ s.card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
  have hsub_m : s ⊆ blockUnion B m := by
    have heq : s ∩ blockUnion B m = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro p hp
    exact (mem_inter.mp (heq.symm ▸ hp)).2
  exact ⟨m, hm1, hmR, hcard_eq, hsub_m, hsmall_k⟩

private lemma cumulativeBrun_identity {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (S : Finset ℕ) (hSR : S ⊆ blockUnion B R) :
    (∑ s ∈ S.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) =
      (∏ p ∈ S, (1 - g p)) -
      ∑ s ∈ S.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ S.filter (fun p => ∀ x ∈ s, p < x), (1 - g p) := by
  induction hcard : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
    have hbd0 : ¬ isBrunBd R B ∅ := by rintro ⟨hne, _⟩; exact Finset.not_nonempty_empty hne
    simp [Finset.filter_singleton, hchi0, hbd0]
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let q := S.min' hne
    let S' := S.erase q
    have hqS : q ∈ S := Finset.min'_mem S hne
    have hqS' : q ∉ S' := Finset.notMem_erase q S
    have hS_eq : insert q S' = S := Finset.insert_erase hqS
    have hcard' : S'.card = n := by
      have h1 : (S.erase q).card = S.card - 1 := Finset.card_erase_of_mem hqS
      dsimp [S']
      omega
    have hS'R : S' ⊆ blockUnion B R := (Finset.erase_subset q S).trans hSR
    have hqmin : ∀ p ∈ S', q < p := by
      intro p hp
      have hpS := Finset.mem_of_mem_erase hp
      have hne' := (Finset.mem_erase.mp hp).1
      exact lt_of_le_of_ne (Finset.min'_le S p hpS) hne'.symm
    have hIH := ih S' hS'R hcard'
    rw [← hS_eq]
    have hLHS_split :
        (∑ s ∈ (insert q S').powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) =
        (1 - g q) * (∑ s ∈ S'.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) -
        ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
          ∏ p ∈ insert q s, g p := by
      rw [Finset.sum_filter, Finset.sum_powerset_insert hqS', ← Finset.sum_add_distrib]
      have hterm (s : Finset ℕ) (hs : s ∈ S'.powerset) :
          ((if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) +
           (if chiBrun R B (insert q s) then (-1 : ℝ) ^ (insert q s).card * ∏ p ∈ insert q s, g p else 0)) =
          (1 - g q) * (if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) -
          (if chiBrun R B s ∧ ¬ chiBrun R B (insert q s) then ∏ p ∈ insert q s, g p else 0) := by
        have hsS' : s ⊆ S' := mem_powerset.mp hs
        have hqs : q ∉ s := fun h => hqS' (hsS' h)
        by_cases hcs : chiBrun R B s
        · by_cases hcq : chiBrun R B (insert q s)
          · simp only [hcs, hcq, not_true_eq_false, and_false, ↓reduceIte, sub_zero,
              Finset.card_insert_of_notMem hqs, Finset.prod_insert hqs, pow_succ]
            ring
          · have hodd : ¬ Even s.card := by
              intro heven
              exact hcq (chiBrun_insert_min_even hord (hsS'.trans hS'R) hqs
                (fun p hp => hqmin p (hsS' hp)) hcs heven)
            have hpow : (-1 : ℝ) ^ s.card = -1 := by
              rw [Nat.not_even_iff_odd] at hodd
              exact hodd.neg_one_pow
            simp only [hcs, hcq, not_false_eq_true, and_self, ↓reduceIte, add_zero,
              Finset.prod_insert hqs, hpow]
            ring
        · have hcq : ¬ chiBrun R B (insert q s) :=
            fun h => hcs (chiBrun_subset (Finset.subset_insert q s) h)
          simp [hcs, hcq]
      calc
        (∑ s ∈ S'.powerset,
            ((if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) +
             (if chiBrun R B (insert q s) then
                (-1 : ℝ) ^ (insert q s).card * ∏ p ∈ insert q s, g p else 0)))
          = ∑ s ∈ S'.powerset,
              ((1 - g q) * (if chiBrun R B s then (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p else 0) -
               (if chiBrun R B s ∧ ¬ chiBrun R B (insert q s) then ∏ p ∈ insert q s, g p else 0)) :=
            Finset.sum_congr rfl hterm
        _ = (1 - g q) * (∑ s ∈ S'.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p) -
            ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
              ∏ p ∈ insert q s, g p := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hLHS_split, hIH, Finset.prod_insert hqS']
    have hRHS_bd :
        (∑ s ∈ (insert q S').powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * ∏ p ∈ (insert q S').filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) =
        (1 - g q) * (∑ s ∈ S'.powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * ∏ p ∈ S'.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) +
        ∑ s ∈ S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s)),
          ∏ p ∈ insert q s, g p := by
      have hpart : (insert q S').powerset.filter (fun s => isBrunBd R B s) =
          (S'.powerset.filter (fun s => isBrunBd R B s)) ∪
          ((S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s))).image
            (insert q)) := by
        ext s
        simp only [mem_filter, mem_powerset, mem_union, mem_image]
        constructor
        · rintro ⟨hs, hbd⟩
          by_cases hqs : q ∈ s
          · right
            refine ⟨s.erase q, ⟨?_, ?_, ?_⟩, Finset.insert_erase hqs⟩
            · intro p hp
              have hpS := hs (Finset.mem_of_mem_erase hp)
              exact (mem_insert.mp hpS).resolve_left (Finset.mem_erase.mp hp).1
            · obtain ⟨hne', _, her⟩ := hbd
              have hmin_eq : s.min' hne' = q := by
                apply le_antisymm (Finset.min'_le s q hqs)
                refine Finset.le_min' s hne' q (fun p hp => ?_)
                rcases mem_insert.mp (hs hp) with rfl | hp'
                · exact le_rfl
                · exact (hqmin p hp').le
              rwa [hmin_eq] at her
            · rw [Finset.insert_erase hqs]
              exact hbd.choose_spec.1
          · left
            refine ⟨fun p hp => (mem_insert.mp (hs hp)).resolve_left (fun h => hqs (h ▸ hp)), hbd⟩
        · rintro (⟨hs, hbd⟩ | ⟨t, ⟨ht, hct, hncq⟩, rfl⟩)
          · exact ⟨hs.trans (Finset.subset_insert q S'), hbd⟩
          · refine ⟨Finset.insert_subset_insert q ht, ?_⟩
            have hne' : (insert q t).Nonempty := Finset.insert_nonempty q t
            have hqt : q ∉ t := fun h => hqS' (ht h)
            have hmin_eq : (insert q t).min' hne' = q := by
              apply le_antisymm (Finset.min'_le _ q (mem_insert_self q t))
              refine Finset.le_min' _ hne' q (fun p hp => ?_)
              rcases mem_insert.mp hp with rfl | hp'
              · exact le_rfl
              · exact (hqmin p (ht hp')).le
            refine ⟨hne', hncq, ?_⟩
            rw [hmin_eq, Finset.erase_insert hqt]
            exact hct
      have hdisj : Disjoint (S'.powerset.filter (fun s => isBrunBd R B s))
          ((S'.powerset.filter (fun s => chiBrun R B s ∧ ¬ chiBrun R B (insert q s))).image
            (insert q)) := by
        refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
        obtain ⟨t, _, rfl⟩ := mem_image.mp hs2
        have hsub : insert q t ⊆ S' := mem_powerset.mp (mem_filter.mp hs1).1
        exact hqS' (hsub (mem_insert_self q t))
      rw [hpart, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsS' : s ⊆ S' := mem_powerset.mp (mem_filter.mp hs).1
        have hqlt : ∀ x ∈ s, q < x := fun x hx => hqmin x (hsS' hx)
        have hfilt : (insert q S').filter (fun p => ∀ x ∈ s, p < x) =
            insert q (S'.filter (fun p => ∀ x ∈ s, p < x)) := by
          ext p
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨rfl | hp, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hp, hlt⟩
          · rintro (rfl | ⟨hp, hlt⟩)
            · exact ⟨Or.inl rfl, hqlt⟩
            · exact ⟨Or.inr hp, hlt⟩
        have hqnot : q ∉ S'.filter (fun p => ∀ x ∈ s, p < x) :=
          fun h => hqS' (mem_filter.mp h).1
        rw [hfilt, Finset.prod_insert hqnot]
        ring
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hfilt_empty : (insert q S').filter (fun p => ∀ x ∈ insert q t, p < x) = ∅ := by
            ext p
            simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
            intro hp hlt
            have hpq : p < q := hlt q (Or.inl rfl)
            rcases hp with rfl | hp'
            · exact lt_irrefl q hpq
            · exact absurd (hqmin p hp') (not_lt.mpr hpq.le)
          rw [hfilt_empty, Finset.prod_empty, mul_one]
        · intro t1 ht1 t2 ht2 heq
          have h1 : q ∉ t1 := fun h => hqS' (mem_powerset.mp (mem_filter.mp ht1).1 h)
          have h2 : q ∉ t2 := fun h => hqS' (mem_powerset.mp (mem_filter.mp ht2).1 h)
          have := congrArg (fun u : Finset ℕ => u.erase q) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hRHS_bd]
    ring

private lemma cumulativeBrun_sieve_le {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (M : Finset ℕ) (hMR : M ⊆ blockUnion B R) :
    (∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card) ≤
      if M = ∅ then 1 else 0 := by
  have hid := cumulativeBrun_identity hord (fun _ => (1 : ℝ)) M hMR
  have h1 : (∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card * ∏ _p ∈ s, (1 : ℝ)) =
      ∑ s ∈ M.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s.card := by
    refine Finset.sum_congr rfl fun s _ => by simp
  have h2 : (∏ _p ∈ M, ((1 : ℝ) - 1)) = if M = ∅ then 1 else 0 := by
    by_cases hM : M = ∅
    · subst hM; simp
    · rw [ite_eq_right hM]
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hM
      exact Finset.prod_eq_zero hp (sub_self 1)
  have h3 : 0 ≤ ∑ s ∈ M.powerset.filter (fun s => isBrunBd R B s),
      (∏ _p ∈ s, (1 : ℝ)) * ∏ _p ∈ M.filter (fun p => ∀ x ∈ s, p < x), ((1 : ℝ) - 1) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg (by simp) (Finset.prod_nonneg fun _ _ => by norm_num)
  rw [h1, h2] at hid
  linarith

/-! #### Ballot DP and exponential-tilt telescoping bound -/

private noncomputable def ballotDP (S0 S : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n =>
      if n ≤ 2 * k + 1 then
        ∑ c ∈ Finset.range (n + 1),
          ballotDP S0 S k (n - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)
      else 0

private noncomputable def ballotBd (S0 S : ℝ) (k : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (2 * (k + 1) + 1),
    ballotDP S0 S k (2 * (k + 1) - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)

private lemma ballotDP_nonneg {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) (k n : ℕ) :
    0 ≤ ballotDP S0 S k n := by
  induction k generalizing n with
  | zero =>
    unfold ballotDP
    split_ifs <;> norm_num
  | succ k ih =>
    unfold ballotDP
    by_cases hn : n ≤ 2 * k + 1
    · rw [ite_eq_left hn]
      refine Finset.sum_nonneg fun c _ => ?_
      have hbase : 0 ≤ if k = 0 then S0 else S := by split_ifs <;> assumption
      exact div_nonneg (mul_nonneg (ih _) (pow_nonneg hbase c)) (Nat.cast_nonneg _)
    · rw [ite_eq_right hn]

private lemma ballotDP_eq_zero_of_ge {S0 S : ℝ} (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ballotDP S0 S k n = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold ballotDP
    rw [ite_eq_right (by omega)]

private def validPrefix (B : ℕ → Finset ℕ) (k n : ℕ) (s : Finset ℕ) : Prop :=
  s.card = n ∧ ∀ j, 1 ≤ j → j ≤ k → (s ∩ blockUnion B j).card ≤ 2 * j - 1

private lemma ballot_sum_split {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (_hg : ∀ p, 0 ≤ g p) (k n : ℕ) (hk : k < R) :
    (∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p) =
      ∑ c ∈ Finset.range (n + 1),
        (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (n - c)),
          ∏ p ∈ s1, g p) * elemSym (B k) g c := by
  have hdisj : Disjoint (blockUnion B k) (B k) := blockUnion_disjoint_block hord hk
  let LHS := (blockUnion B (k + 1)).powerset.filter (validPrefix B k n)
  have hpart : (∑ s ∈ LHS, ∏ p ∈ s, g p) =
      ∑ c ∈ Finset.range (n + 1),
        ∑ s ∈ LHS.filter (fun s => (s ∩ B k).card = c), ∏ p ∈ s, g p := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hs
        have hle : (s ∩ B k).card ≤ n := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := B k))
          have hc := (mem_filter.mp hs).2.1
          omega
        exact ⟨(s ∩ B k).card, by omega, hs, rfl⟩
      · rintro ⟨_, _, hs, _⟩
        exact hs
    · intro c1 _ c2 _ hne
      refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn : c ≤ n := by have := mem_range.mp hc; omega
  rw [elemSym, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s ∩ blockUnion B k, s ∩ B k)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hsL, hsc⟩ := mem_filter.mp hs
    obtain ⟨hsp, hcard, hchi⟩ := mem_filter.mp hsL
    have hsub : s ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp hsp
    have hunion : s = (s ∩ blockUnion B k) ∪ (s ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hsub).symm
    have hdisj_s : Disjoint (s ∩ blockUnion B k) (s ∩ B k) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_sum : (s ∩ blockUnion B k).card + (s ∩ B k).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj_s, ← hunion, hcard]
    refine Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr Finset.inter_subset_right,
      ⟨show (s ∩ blockUnion B k).card = n - c by omega, fun j hj1 hjk => ?_⟩⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hsc⟩⟩
    have hinter : (s ∩ blockUnion B k) ∩ blockUnion B j = s ∩ blockUnion B j := by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (blockUnion_mono B hjk)]
    rw [hinter]
    exact hchi j hj1 hjk
  · intro s1 hs1 s2 hs2 heq
    have hsub1 : s1 ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs1).1).1
    have hsub2 : s2 ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs2).1).1
    have hu1 : s1 = (s1 ∩ blockUnion B k) ∪ (s1 ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub1).symm
    have hu2 : s2 = (s2 ∩ blockUnion B k) ∪ (s2 ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub2).symm
    rw [hu1, hu2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1sub, h1card, h1chi⟩ := mem_filter.mp hp1
    obtain ⟨h2sub, h2card⟩ := Finset.mem_powersetCard.mp hp2
    have h1s : p.1 ⊆ blockUnion B k := mem_powerset.mp h1sub
    have hdisj_p : Disjoint p.1 p.2 := hdisj.mono h1s h2sub
    have hi1 : (p.1 ∪ p.2) ∩ blockUnion B k = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1s,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h2sub),
        Finset.union_empty]
    have hi2 : (p.1 ∪ p.2) ∩ B k = p.2 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1s),
        Finset.empty_union]
    refine ⟨p.1 ∪ p.2, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ⟨?_, ?_⟩⟩, ?_⟩,
      Prod.ext hi1 hi2⟩
    · rw [blockUnion_succ]
      exact Finset.union_subset_union h1s h2sub
    · rw [Finset.card_union_of_disjoint hdisj_p, h1card, h2card]; omega
    · intro j hj1 hjk
      have hinter : (p.1 ∪ p.2) ∩ blockUnion B j = p.1 ∩ blockUnion B j := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.symm.mono h2sub (blockUnion_mono B hjk)),
          Finset.union_empty]
      rw [hinter]
      exact h1chi j hj1 hjk
    · rw [hi2]; exact h2card
  · intro s hs
    have hsub : s ⊆ blockUnion B k ∪ B k := by
      rw [← blockUnion_succ]; exact mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
    have hu : s = (s ∩ blockUnion B k) ∪ (s ∩ B k) := by
      rw [← Finset.inter_union_distrib_left]; exact (Finset.inter_eq_left.mpr hsub).symm
    have hdisj_s : Disjoint (s ∩ blockUnion B k) (s ∩ B k) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    nth_rw 1 [hu]
    exact Finset.prod_union hdisj_s

private lemma sum_valid_le_ballotDP {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S)
    (hB0 : (∑ p ∈ B 0, g p) ≤ S0) (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ S) :
    ∀ k, k ≤ R → ∀ n,
      (∑ s ∈ (blockUnion B k).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p) ≤
        ballotDP S0 S k n := by
  intro k
  induction k with
  | zero =>
    intro _ n
    have hU0 : blockUnion B 0 = ∅ := by simp [blockUnion]
    rw [hU0]
    unfold ballotDP
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl]
      have hfilt : ((∅ : Finset ℕ).powerset.filter (validPrefix B 0 0)) = {∅} := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, Finset.subset_empty, mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, Finset.card_empty, fun j hj1 hj0 => by omega⟩
      rw [hfilt]
      simp
    · rw [ite_eq_right hn]
      have hempty : ((∅ : Finset ℕ).powerset.filter (validPrefix B 0 n)) = ∅ := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, Finset.subset_empty, notMem_empty,
          iff_false, not_and]
        rintro rfl hcard _
        exact hn (by simpa using hcard.symm)
      rw [hempty, Finset.sum_empty]
  | succ k ih =>
    intro hkR n
    unfold ballotDP
    by_cases hn : n ≤ 2 * k + 1
    · rw [ite_eq_left hn]
      have hsub : (blockUnion B (k + 1)).powerset.filter (validPrefix B (k + 1) n) ⊆
          (blockUnion B (k + 1)).powerset.filter (validPrefix B k n) := by
        intro s hs
        obtain ⟨hsp, hc, hchi⟩ := mem_filter.mp hs
        exact mem_filter.mpr ⟨hsp, hc, fun j hj1 hjk => hchi j hj1 (by omega)⟩
      calc
        _ ≤ ∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k n), ∏ p ∈ s, g p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _)
        _ = ∑ c ∈ Finset.range (n + 1),
              (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (n - c)),
                ∏ p ∈ s1, g p) * elemSym (B k) g c :=
            ballot_sum_split hord g hg k n (by omega)
        _ ≤ ∑ c ∈ Finset.range (n + 1),
              ballotDP S0 S k (n - c) * ((if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have h1 := ih (by omega) (n - c)
            have h2 := elemSym_le_pow_div_fact (B k) g (fun p _ => hg p) c
            have hBk_le : (∑ p ∈ B k, g p) ≤ if k = 0 then S0 else S := by
              by_cases hk0 : k = 0
              · subst hk0; simpa using hB0
              · rw [ite_eq_right hk0]; exact hBk k (by omega) (by omega)
            have h3 : (∑ p ∈ B k, g p) ^ c / (c.factorial : ℝ) ≤
                (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg _) hBk_le c)
                (Nat.cast_nonneg _)
            have hnn1 : 0 ≤ elemSym (B k) g c := elemSym_nonneg _ _ (fun p _ => hg p) c
            have hnn2 : 0 ≤ ballotDP S0 S k (n - c) := ballotDP_nonneg hS0 hS k (n - c)
            exact mul_le_mul h1 (h2.trans h3) hnn1 hnn2
        _ = ∑ c ∈ Finset.range (n + 1),
              ballotDP S0 S k (n - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right hn]
      have hempty : (blockUnion B (k + 1)).powerset.filter (validPrefix B (k + 1) n) = ∅ := by
        ext s
        simp only [validPrefix, mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
        intro hsp hcard hchi
        have hself := hchi (k + 1) (by omega) le_rfl
        rw [Finset.inter_eq_left.mpr hsp, hcard] at hself
        omega
      rw [hempty, Finset.sum_empty]

private lemma sum_bd_layer_le_ballotBd {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S)
    (hB0 : (∑ p ∈ B 0, g p) ≤ S0) (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ S)
    {k : ℕ} (hk : k < R) :
    (∑ s ∈ (blockUnion B (k + 1)).powerset.filter (validPrefix B k (2 * (k + 1))),
        ∏ p ∈ s, g p) ≤ ballotBd S0 S k := by
  rw [ballot_sum_split hord g hg k (2 * (k + 1)) hk]
  unfold ballotBd
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 := sum_valid_le_ballotDP hord g hg hS0 hS hB0 hBk k (by omega) (2 * (k + 1) - c)
  have h2 := elemSym_le_pow_div_fact (B k) g (fun p _ => hg p) c
  have hBk_le : (∑ p ∈ B k, g p) ≤ if k = 0 then S0 else S := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using hB0
    · rw [ite_eq_right hk0]; exact hBk k (by omega) hk
  have h3 : (∑ p ∈ B k, g p) ^ c / (c.factorial : ℝ) ≤
      (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg _) hBk_le c)
      (Nat.cast_nonneg _)
  have hnn1 : 0 ≤ elemSym (B k) g c := elemSym_nonneg _ _ (fun p _ => hg p) c
  have hnn2 : 0 ≤ ballotDP S0 S k (2 * (k + 1) - c) := ballotDP_nonneg hS0 hS k _
  calc
    (∑ s1 ∈ (blockUnion B k).powerset.filter (validPrefix B k (2 * (k + 1) - c)), ∏ p ∈ s1, g p) *
        elemSym (B k) g c
      ≤ ballotDP S0 S k (2 * (k + 1) - c) * ((if k = 0 then S0 else S) ^ c / (c.factorial : ℝ)) :=
        mul_le_mul h1 (h2.trans h3) hnn1 hnn2
    _ = ballotDP S0 S k (2 * (k + 1) - c) * (if k = 0 then S0 else S) ^ c / (c.factorial : ℝ) := by
        ring

private noncomputable def ballotPot (S0 S : ℝ) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 * k), ballotDP S0 S k n * (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * k)

private lemma ballotPot_nonneg {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) (k : ℕ) :
    0 ≤ ballotPot S0 S k :=
  div_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (ballotDP_nonneg hS0 hS k n) (by positivity))
    (by positivity)

private lemma ballot_tilt_step {S0 S : ℝ} (hS0 : 0 ≤ S0) (hS : 0 ≤ S) {k : ℕ} (hk : 1 ≤ k) :
    ballotBd S0 S k + ballotPot S0 S (k + 1) ≤
      (Real.exp (5 * S) / 25) * ballotPot S0 S k := by
  have hk0 : k ≠ 0 := by omega
  have hcombine : ballotBd S0 S k + ballotPot S0 S (k + 1) =
      (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * (k + 1)) := by
    rw [Finset.sum_range_succ, add_div]
    have hlast : (∑ c ∈ Finset.range (2 * (k + 1) + 1),
        ballotDP S0 S k (2 * (k + 1) - c) * S ^ c / (c.factorial : ℝ)) * (5 : ℝ) ^ (2 * (k + 1)) /
        (5 : ℝ) ^ (2 * (k + 1)) = ballotBd S0 S k := by
      rw [mul_div_cancel_right₀ _ (by positivity)]
      unfold ballotBd
      refine Finset.sum_congr rfl fun c _ => by rw [ite_eq_right hk0]
    rw [hlast, add_comm]
    congr 1
    unfold ballotPot
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ 2 * k + 1 := by have := mem_range.mp hn; omega
    have hdp_eq : ballotDP S0 S (k + 1) n =
        ∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ) := by
      rw [ballotDP, ite_eq_left hn_le]
      refine Finset.sum_congr rfl fun c _ => by rw [ite_eq_right hk0]
    rw [hdp_eq]
  rw [hcombine]
  have hnum_le :
      (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) ≤
      (∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) * Real.exp (5 * S) := by
    have hprod_expand :
        (∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) *
        (∑ c ∈ Finset.range (2 * (k + 1) + 1), (5 * S) ^ c / (c.factorial : ℝ)) =
        ∑ mc ∈ Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1),
          (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun mc _ => ?_
      rw [mul_pow, pow_add]
      ring
    have hdouble_le :
        (∑ n ∈ Finset.range (2 * (k + 1) + 1),
          (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
            (5 : ℝ) ^ n) ≤
        ∑ mc ∈ Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1),
          (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
      let pairs := (Finset.range (2 * (k + 1) + 1)).sigma (fun n => Finset.range (n + 1))
      have hlhs_eq :
          (∑ n ∈ Finset.range (2 * (k + 1) + 1),
            (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
              (5 : ℝ) ^ n) =
          ∑ p ∈ pairs,
            (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      rw [hlhs_eq]
      let pairs' := pairs.filter (fun p => p.1 - p.2 < 2 * k)
      have hfilt_eq :
          (∑ p ∈ pairs, (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1) =
          ∑ p ∈ pairs', (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hlt
        · rfl
        · push Not at hlt
          rw [ballotDP_eq_zero_of_ge k (p.1 - p.2) hk hlt, zero_mul, zero_div, zero_mul]
      rw [hfilt_eq]
      have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => (p.1 - p.2, p.2)) (pairs' : Set (Σ _ : ℕ, ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        have h1le : p1.2 ≤ p1.1 := by
          have := (Finset.mem_sigma.mp (mem_filter.mp hp1).1).2
          have := mem_range.mp this
          omega
        have h2le : p2.2 ≤ p2.1 := by
          have := (Finset.mem_sigma.mp (mem_filter.mp hp2).1).2
          have := mem_range.mp this
          omega
        have hfst : p1.1 - p1.2 = p2.1 - p2.2 := (Prod.mk.inj heq).1
        have hsnd : p1.2 = p2.2 := (Prod.mk.inj heq).2
        have h1eq : p1.1 = p2.1 := by omega
        cases p1; cases p2
        simp only at h1eq hsnd
        subst h1eq; subst hsnd; rfl
      have himg_sub : pairs'.image (fun p => (p.1 - p.2, p.2)) ⊆
          Finset.range (2 * k) ×ˢ Finset.range (2 * (k + 1) + 1) := by
        intro mc hmc
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hmc
        obtain ⟨hps, hlt⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hps
        have hn := mem_range.mp hp1
        have hc := mem_range.mp hp2
        exact Finset.mem_product.mpr ⟨mem_range.mpr hlt, mem_range.mpr (by omega)⟩
      have hsum_img :
          (∑ p ∈ pairs', (ballotDP S0 S k (p.1 - p.2) * S ^ p.2 / (p.2.factorial : ℝ)) * (5 : ℝ) ^ p.1) =
          ∑ mc ∈ pairs'.image (fun p => (p.1 - p.2, p.2)),
            (ballotDP S0 S k mc.1 * S ^ mc.2 / (mc.2.factorial : ℝ)) * (5 : ℝ) ^ (mc.1 + mc.2) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hle : p.2 ≤ p.1 := by
          have := mem_range.mp (Finset.mem_sigma.mp (mem_filter.mp hp).1).2
          omega
        rw [Nat.sub_add_cancel hle]
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun mc _ _ =>
        mul_nonneg (div_nonneg (mul_nonneg (ballotDP_nonneg hS0 hS k mc.1) (pow_nonneg hS mc.2))
          (Nat.cast_nonneg _)) (by positivity))
    have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 5 * S by linarith) (2 * (k + 1) + 1)
    have hnn : 0 ≤ ∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (ballotDP_nonneg hS0 hS k m) (by positivity)
    exact hdouble_le.trans (hprod_expand ▸ mul_le_mul_of_nonneg_left hexp hnn)
  calc
    (∑ n ∈ Finset.range (2 * (k + 1) + 1),
        (∑ c ∈ Finset.range (n + 1), ballotDP S0 S k (n - c) * S ^ c / (c.factorial : ℝ)) *
          (5 : ℝ) ^ n) / (5 : ℝ) ^ (2 * (k + 1))
      ≤ ((∑ m ∈ Finset.range (2 * k), ballotDP S0 S k m * (5 : ℝ) ^ m) * Real.exp (5 * S)) /
          (5 : ℝ) ^ (2 * (k + 1)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = (Real.exp (5 * S) / 25) * ballotPot S0 S k := by
        unfold ballotPot
        have hpow : (5 : ℝ) ^ (2 * (k + 1)) = 25 * (5 : ℝ) ^ (2 * k) := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
        rw [hpow]
        ring

private lemma numerical_exp_bounds :
    Real.log (25 / 12 : ℝ) ≤ 734 / 1000 ∧
    Real.log (5 / 3 : ℝ) ≤ 511 / 1000 ∧
    Real.exp (2 / 1000 : ℝ) ≤ 1003 / 1000 ∧
    Real.exp (513 / 1000 : ℝ) ≤ (5 / 3 : ℝ) * (1003 / 1000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 734 / 1000) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 511 / 1000) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound (x := (2 / 1000 : ℝ)) (n := 3) (by norm_num) (by decide)
    have h2 := (abs_le.mp h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith
  · have h := Real.exp_bound (x := (513 / 1000 : ℝ)) (n := 6) (by norm_num) (by decide)
    have h2 := (abs_le.mp h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    linarith

private lemma ballot_telescope_bound (R : ℕ) :
    let S0 : ℝ := 736 / 1000
    let S : ℝ := 513 / 1000
    let eS0 : ℝ := (25 / 12 : ℝ) * (1003 / 1000)
    let eS : ℝ := (5 / 3 : ℝ) * (1003 / 1000)
    (∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k)) ≤ 95 / 100 := by
  intro S0 S eS0 eS
  have hS0 : (0 : ℝ) ≤ S0 := by dsimp [S0]; norm_num
  have hS : (0 : ℝ) ≤ S := by dsimp [S]; norm_num
  have heS0 : (0 : ℝ) ≤ eS0 := by dsimp [eS0]; norm_num
  have heS : (0 : ℝ) ≤ eS := by dsimp [eS]; norm_num
  have hnum := numerical_exp_bounds
  have hexp5 : Real.exp (5 * S) ≤ eS ^ 5 := by
    have heq : Real.exp (5 * S) = (Real.exp S) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos S).le hnum.2.2.2 5
  let rho : ℝ := eS ^ 6 / 25
  have hrho_le1 : rho ≤ 1 := by dsimp [rho, eS]; norm_num
  let Bpot : ℕ → ℝ := fun k => ballotPot S0 S k * (eS0 * eS ^ (k - 1))
  have hBpot_nn (k : ℕ) : 0 ≤ Bpot k :=
    mul_nonneg (ballotPot_nonneg hS0 hS k) (mul_nonneg heS0 (pow_nonneg heS _))
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ballotBd S0 S k * (eS0 * eS ^ k) + Bpot (k + 1) ≤ rho * Bpot k := by
    intro k hk
    have h1 := ballot_tilt_step hS0 hS hk
    have h2 : ballotBd S0 S k + ballotPot S0 S (k + 1) ≤ (eS ^ 5 / 25) * ballotPot S0 S k := by
      have hdiv : Real.exp (5 * S) / 25 ≤ eS ^ 5 / 25 :=
        div_le_div_of_nonneg_right hexp5 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hdiv (ballotPot_nonneg hS0 hS k)
      exact h1.trans hmul
    have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ eS0 * eS ^ k by positivity)
    have hsub : k = (k - 1) + 1 := by omega
    calc
      ballotBd S0 S k * (eS0 * eS ^ k) + Bpot (k + 1)
        = (ballotBd S0 S k + ballotPot S0 S (k + 1)) * (eS0 * eS ^ k) := by
            dsimp [Bpot]; ring
      _ ≤ (eS ^ 5 / 25) * ballotPot S0 S k * (eS0 * eS ^ k) := hmul
      _ = rho * Bpot k := by
            dsimp [rho, Bpot]
            nth_rw 2 [hsub]
            rw [pow_succ]
            ring
  have htele : ∀ m : ℕ, 2 ≤ m →
      (∑ k ∈ Finset.Ico 1 m, ballotBd S0 S k * (eS0 * eS ^ k)) + Bpot m ≤ rho * Bpot 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton]
      exact hstep 1 le_rfl
    | succ m hm ih =>
      have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hnot : m ∉ Finset.Ico 1 m := by simp
      rw [hIco, Finset.sum_insert hnot]
      have hs := hstep m (by omega)
      have hr : rho * Bpot m ≤ Bpot m := mul_le_of_le_one_left (hBpot_nn m) hrho_le1
      linarith
  have hbd0 : ballotBd S0 S 0 = S0 ^ 2 / 2 := by
    unfold ballotBd
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ballotDP, Nat.factorial]
    norm_num
  have hB1 : Bpot 1 = (1 / 25 + S0 / 5) * eS0 := by
    dsimp [Bpot]
    unfold ballotPot
    rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : ballotDP S0 S 1 0 = 1 := by
      rw [ballotDP, ite_eq_left (by decide), Finset.sum_range_one]
      simp [ballotDP]
    have hd1 : ballotDP S0 S 1 1 = S0 := by
      rw [ballotDP, ite_eq_left (by decide), Finset.sum_range_succ, Finset.sum_range_one]
      simp [ballotDP, Nat.factorial]
    rw [hd0, hd1]
    ring
  have hnum_final : (S0 ^ 2 / 2) * eS0 + rho * ((1 / 25 + S0 / 5) * eS0) ≤ 95 / 100 := by
    dsimp [S0, rho, eS0, eS]
    norm_num
  by_cases hR0 : R = 0
  · subst hR0; norm_num
  · by_cases hR1 : R = 1
    · subst hR1
      rw [Finset.sum_range_one, pow_zero, mul_one, hbd0]
      have hnn : 0 ≤ rho * ((1 / 25 + S0 / 5) * eS0) := by
        dsimp [rho, S0, eS0, eS]; positivity
      linarith
    · have hR2 : 2 ≤ R := by omega
      have hsplit : Finset.range R = insert 0 (Finset.Ico 1 R) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      have h0not : 0 ∉ Finset.Ico 1 R := by simp
      rw [hsplit, Finset.sum_insert h0not, pow_zero, mul_one, hbd0]
      have ht := htele R hR2
      have hBR := hBpot_nn R
      rw [hB1] at ht
      linarith

private lemma inv_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u)⁻¹ ≤ Real.exp (u + 2 * u ^ 2) := by
  have h1u : 0 < 1 - u := by linarith
  have hmul : 1 ≤ (1 - u) * Real.exp (u + 2 * u ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u + 2 * u ^ 2 by positivity) 2
    have hexp : 1 + (u + 2 * u ^ 2) ≤ Real.exp (u + 2 * u ^ 2) := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hpoly : 1 ≤ (1 - u) * (1 + (u + 2 * u ^ 2)) := by
      have hid : (1 - u) * (1 + (u + 2 * u ^ 2)) - 1 = u ^ 2 * (1 - 2 * u) := by ring
      have hnn : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
      linarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1u.le)
  exact inv_le_of_inv_le₀ (Real.exp_pos _) (by
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith)

private lemma cumulativeBrun_main_lower {R : ℕ} {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (g : ℕ → ℝ) (hg0 : ∀ p, 0 ≤ g p) (hg1 : ∀ p ∈ blockUnion B R, g p ≤ 1 / 2)
    (hS0 : (∑ p ∈ B 0, g p) ≤ 736 / 1000)
    (hBk : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, g p) ≤ 513 / 1000)
    (hV0 : (∏ p ∈ B 0, (1 - g p)⁻¹) ≤ (25 / 12 : ℝ) * (1003 / 1000))
    (hVk : ∀ j, 1 ≤ j → j < R → (∏ p ∈ B j, (1 - g p)⁻¹) ≤ (5 / 3 : ℝ) * (1003 / 1000)) :
    (1 / 20 : ℝ) * (∏ p ∈ blockUnion B R, (1 - g p)) ≤
      ∑ s ∈ (blockUnion B R).powerset.filter (chiBrun R B),
        (-1 : ℝ) ^ s.card * ∏ p ∈ s, g p := by
  let P := blockUnion B R
  let V := ∏ p ∈ P, (1 - g p)
  have hV_pos : 0 < V := Finset.prod_pos fun p hp => by linarith [hg1 p hp]
  have hid := cumulativeBrun_identity hord g P Subset.rfl
  rw [hid]
  let S0 : ℝ := 736 / 1000
  let S : ℝ := 513 / 1000
  let eS0 : ℝ := (25 / 12 : ℝ) * (1003 / 1000)
  let eS : ℝ := (5 / 3 : ℝ) * (1003 / 1000)
  have hprod_inv_U : ∀ m : ℕ, 1 ≤ m → m ≤ R →
      (∏ p ∈ blockUnion B m, (1 - g p)⁻¹) ≤ eS0 * eS ^ (m - 1) := by
    intro m hm1 hmR
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hU1 : blockUnion B 1 = B 0 := by simp [blockUnion]
      rw [hU1, Nat.sub_self, pow_zero, mul_one]
      exact hV0
    | succ m hm1 ih =>
      rw [blockUnion_succ, Finset.prod_union (blockUnion_disjoint_block hord (by omega))]
      have h1 := ih (by omega)
      have h2 := hVk m hm1 (by omega)
      have hnn2 : 0 ≤ ∏ p ∈ B m, (1 - g p)⁻¹ :=
        Finset.prod_nonneg fun p hp =>
          inv_nonneg.mpr (by
            have : p ∈ blockUnion B R := mem_biUnion.mpr ⟨m, mem_range.mpr (by omega), hp⟩
            linarith [hg1 p this])
      calc
        _ ≤ (eS0 * eS ^ (m - 1)) * eS := mul_le_mul h1 h2 hnn2 (by dsimp [eS0, eS]; positivity)
        _ = eS0 * eS ^ ((m + 1) - 1) := by
            have : (m + 1) - 1 = (m - 1) + 1 := by omega
            rw [this, pow_succ]
            ring
  have hbd_factor : ∀ s ∈ P.powerset.filter (fun s => isBrunBd R B s), ∀ m : ℕ,
      1 ≤ m → m ≤ R → s ⊆ blockUnion B m →
      (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤ V * (eS0 * eS ^ (m - 1)) := by
    intro s _ m hm1 hmR hsm
    have hsub : P \ blockUnion B m ⊆ P.filter (fun p => ∀ x ∈ s, p < x) := by
      intro p hp
      obtain ⟨hpP, hpnot⟩ := Finset.mem_sdiff.mp hp
      refine mem_filter.mpr ⟨hpP, fun x hx => ?_⟩
      obtain ⟨j1, hj1, hxj1⟩ := mem_biUnion.mp (hsm hx)
      obtain ⟨j2, hj2, hpj2⟩ := mem_biUnion.mp hpP
      have hj1m : j1 < m := mem_range.mp hj1
      have hj2R : j2 < R := mem_range.mp hj2
      have hj_lt : j1 < j2 := by
        by_contra hle
        push Not at hle
        exact hpnot (mem_biUnion.mpr ⟨j2, mem_range.mpr (lt_of_le_of_lt hle hj1m), hpj2⟩)
      exact hord j1 j2 hj_lt hj2R x hxj1 p hpj2
    have hprod_le : (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤
        ∏ p ∈ P \ blockUnion B m, (1 - g p) := by
      have hdisj : Disjoint (P \ blockUnion B m)
          (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) := Finset.disjoint_sdiff
      have hunion : (P \ blockUnion B m) ∪
          (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) =
          P.filter (fun p => ∀ x ∈ s, p < x) := Finset.union_sdiff_of_subset hsub
      rw [← hunion, Finset.prod_union hdisj]
      have hnn : 0 ≤ ∏ p ∈ P \ blockUnion B m, (1 - g p) :=
        Finset.prod_nonneg fun p hp => by linarith [hg1 p (Finset.mem_sdiff.mp hp).1]
      have hle1 : ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m), (1 - g p) ≤ 1 := by
        have := prod_one_sub_mem_unit (P.filter (fun p => ∀ x ∈ s, p < x) \ (P \ blockUnion B m)) g
          (fun p hp => ⟨hg0 p, by linarith [hg1 p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1]⟩)
        exact this.2
      exact mul_le_of_le_one_right hnn hle1
    have hV_eq : (∏ p ∈ P \ blockUnion B m, (1 - g p)) = V * ∏ p ∈ blockUnion B m, (1 - g p)⁻¹ := by
      have hUsub : blockUnion B m ⊆ P := blockUnion_mono B hmR
      have hsplit : (∏ p ∈ P \ blockUnion B m, (1 - g p)) * (∏ p ∈ blockUnion B m, (1 - g p)) = V := by
        rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hUsub]
      have hne : (∏ p ∈ blockUnion B m, (1 - g p)) ≠ 0 :=
        ne_of_gt (Finset.prod_pos fun p hp => by linarith [hg1 p (hUsub hp)])
      rw [Finset.prod_inv_distrib, ← hsplit, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    calc
      (∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p))
        ≤ ∏ p ∈ P \ blockUnion B m, (1 - g p) := hprod_le
      _ = V * ∏ p ∈ blockUnion B m, (1 - g p)⁻¹ := hV_eq
      _ ≤ V * (eS0 * eS ^ (m - 1)) := mul_le_mul_of_nonneg_left (hprod_inv_U m hm1 hmR) hV_pos.le
  have hbd_sum_le :
      (∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p)) ≤
      V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) := by
    let layer (k : ℕ) : Finset (Finset ℕ) :=
      (blockUnion B (k + 1)).powerset.filter (validPrefix B k (2 * (k + 1)))
    have hbd_sub : P.powerset.filter (fun s => isBrunBd R B s) ⊆
        (Finset.range R).biUnion layer := by
      intro s hs
      obtain ⟨hsp, hbd⟩ := mem_filter.mp hs
      obtain ⟨m, hm1, hmR, hcard, hsub_m, hsmall⟩ := isBrunBd_spec hord (mem_powerset.mp hsp) hbd
      refine mem_biUnion.mpr ⟨m - 1, mem_range.mpr (by omega), ?_⟩
      have hm_eq : (m - 1) + 1 = m := by omega
      refine mem_filter.mpr ⟨mem_powerset.mpr (hm_eq.symm ▸ hsub_m), ⟨by omega, ?_⟩⟩
      intro j hj1 hjm
      exact hsmall j hj1 (by omega)
    have hdisj_layers : Set.PairwiseDisjoint (Finset.range R : Set ℕ) layer := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun s hs1 hs2 => ?_
      have c1 := (mem_filter.mp hs1).2.1
      have c2 := (mem_filter.mp hs2).2.1
      omega
    have hterm_le : ∀ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
        (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p) ≤
        (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) := by
      intro s hs
      obtain ⟨hsp, hbd⟩ := mem_filter.mp hs
      obtain ⟨m, hm1, hmR, hcard, hsub_m, _⟩ := isBrunBd_spec hord (mem_powerset.mp hsp) hbd
      have hdiv : s.card / 2 = m := by omega
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left (hbd_factor s hs m hm1 hmR hsub_m)
        (Finset.prod_nonneg fun p _ => hg0 p)
    calc
      (∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
          (∏ p ∈ s, g p) * ∏ p ∈ P.filter (fun p => ∀ x ∈ s, p < x), (1 - g p))
        ≤ ∑ s ∈ P.powerset.filter (fun s => isBrunBd R B s),
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ s ∈ (Finset.range R).biUnion layer,
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbd_sub (fun s _ _ =>
            mul_nonneg (Finset.prod_nonneg fun p _ => hg0 p)
              (mul_nonneg hV_pos.le (by dsimp [eS0, eS]; positivity)))
      _ = ∑ k ∈ Finset.range R, ∑ s ∈ layer k,
            (∏ p ∈ s, g p) * (V * (eS0 * eS ^ (s.card / 2 - 1))) :=
          Finset.sum_biUnion hdisj_layers
      _ = ∑ k ∈ Finset.range R, (∑ s ∈ layer k, ∏ p ∈ s, g p) * (V * (eS0 * eS ^ k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hc : s.card = 2 * (k + 1) := (mem_filter.mp hs).2.1
          have hdiv : s.card / 2 - 1 = k := by omega
          rw [hdiv]
      _ ≤ ∑ k ∈ Finset.range R, ballotBd S0 S k * (V * (eS0 * eS ^ k)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkR : k < R := mem_range.mp hk
          have hlayer := sum_bd_layer_le_ballotBd hord g hg0 (by norm_num : (0 : ℝ) ≤ S0)
            (by norm_num : (0 : ℝ) ≤ S) hS0 hBk hkR
          exact mul_le_mul_of_nonneg_right hlayer
            (mul_nonneg hV_pos.le (by dsimp [eS0, eS]; positivity))
      _ = V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
  have htele : (∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k)) ≤ 95 / 100 :=
    ballot_telescope_bound R
  have hbd_95 : V * ∑ k ∈ Finset.range R, ballotBd S0 S k * (eS0 * eS ^ k) ≤ V * (95 / 100) :=
    mul_le_mul_of_nonneg_left htele hV_pos.le
  have hbd_tot := hbd_sum_le.trans hbd_95
  have hsub := sub_le_sub_left hbd_tot V
  have hring : (1 / 20 : ℝ) * V = V - V * (95 / 100) := by ring
  rw [hring]
  exact hsub

private lemma chiBrun_prod_le {R : ℕ} (hR : 1 ≤ R) {B : ℕ → Finset ℕ}
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {z0 : ℝ} (hz0 : 1 < z0)
    (e : ℕ → ℝ) (he0 : e 0 = 1) (he_pos : ∀ j, 0 < e j)
    (he_dec : ∀ j, e (j + 1) ≤ e j)
    (he_sum : (∑ j ∈ Finset.range (R - 1), e (j + 1)) ≤ 6 / 5)
    (hB_hi : ∀ j < R, ∀ p ∈ B j, 1 ≤ p ∧ (p : ℝ) ≤ z0 ^ e j)
    {s : Finset ℕ} (hsR : s ⊆ blockUnion B R) (hchi : chiBrun R B s) :
    (∏ p ∈ s, (p : ℝ)) ≤ z0 ^ (17 / 5 : ℝ) := by
  have hlogz : 0 < Real.log z0 := Real.log_pos hz0
  have hprod_pos : 0 < ∏ p ∈ s, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
    exact_mod_cast (show 0 < p by have := (hB_hi j (mem_range.mp hj) p hpj).1; omega)
  have hlog_le : Real.log (∏ p ∈ s, (p : ℝ)) ≤ (17 / 5 : ℝ) * Real.log z0 := by
    have hlog_prod : Real.log (∏ p ∈ s, (p : ℝ)) = ∑ p ∈ s, Real.log (p : ℝ) := by
      refine Real.log_prod fun p hp => ?_
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
      exact_mod_cast (show p ≠ 0 by have := (hB_hi j (mem_range.mp hj) p hpj).1; omega)
    rw [hlog_prod]
    have hpart_s : s = (Finset.range R).biUnion (fun j => s ∩ B j) := by
      ext p
      simp only [mem_biUnion, mem_range, mem_inter]
      constructor
      · intro hp
        obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp (hsR hp)
        exact ⟨j, mem_range.mp hj, hp, hpj⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    have hdisj_s : Set.PairwiseDisjoint (Finset.range R : Set ℕ) (fun j => s ∩ B j) := by
      intro j1 hj1 j2 hj2 hne
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have hb1 := (mem_inter.mp h1).2
      have hb2 := (mem_inter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl p (hord j1 j2 hlt (mem_range.mp hj2) p hb1 p hb2)
      · exact lt_irrefl p (hord j2 j1 hgt (mem_range.mp hj1) p hb2 p hb1)
    have hsum_blocks : (∑ p ∈ s, Real.log (p : ℝ)) ≤
        (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) * Real.log z0 := by
      nth_rw 1 [hpart_s]
      rw [Finset.sum_biUnion hdisj_s, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjR : j < R := mem_range.mp hj
      calc
        (∑ p ∈ s ∩ B j, Real.log (p : ℝ))
          ≤ ∑ _p ∈ s ∩ B j, e j * Real.log z0 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpB := (mem_inter.mp hp).2
            have hinfo := hB_hi j hjR p hpB
            have h1 : Real.log (p : ℝ) ≤ Real.log (z0 ^ e j) :=
              Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) hinfo.2
            rwa [Real.log_rpow (by linarith)] at h1
        _ = ((s ∩ B j).card : ℝ) * e j * Real.log z0 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    let t : ℕ → ℝ := fun k => ((s ∩ blockUnion B k).card : ℝ)
    have ht0 : t 0 = 0 := by simp [t, blockUnion]
    have hdiff : ∀ j < R, ((s ∩ B j).card : ℝ) = t (j + 1) - t j := by
      intro j hj
      dsimp [t]
      have hu : s ∩ blockUnion B (j + 1) = (s ∩ blockUnion B j) ∪ (s ∩ B j) := by
        rw [blockUnion_succ, Finset.inter_union_distrib_left]
      have hd : Disjoint (s ∩ blockUnion B j) (s ∩ B j) :=
        (blockUnion_disjoint_block hord hj).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hu, Finset.card_union_of_disjoint hd]
      push_cast
      ring
    have habel : ∀ m : ℕ, 1 ≤ m → ∀ f : ℕ → ℝ, f 0 = 0 →
        (∑ j ∈ Finset.range m, (f (j + 1) - f j) * e j) =
          f m * e (m - 1) + ∑ j ∈ Finset.range (m - 1), f (j + 1) * (e j - e (j + 1)) := by
      intro m hm f hf0
      induction m, hm using Nat.le_induction with
      | base =>
        simp [hf0]
      | succ m hm ih =>
        rw [Finset.sum_range_succ, ih, show m + 1 - 1 = m by omega]
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsum_m : (∑ j ∈ Finset.range m, f (j + 1) * (e j - e (j + 1))) =
            (∑ j ∈ Finset.range (m - 1), f (j + 1) * (e j - e (j + 1))) +
              f m * (e (m - 1) - e m) := by
          nth_rw 1 [hm_eq]
          rw [Finset.sum_range_succ, show m - 1 + 1 = m by omega]
        rw [hsum_m]
        ring
    let cap : ℕ → ℝ := fun k => if k = 0 then 0 else (2 * (k : ℝ) - 1)
    have hcap0 : cap 0 = 0 := rfl
    have hcap_diff : ∀ j, cap (j + 1) - cap j = if j = 0 then 1 else 2 := by
      intro j
      cases j with
      | zero => dsimp [cap]; norm_num
      | succ j =>
        dsimp [cap]
        push_cast
        ring
    have ht_le_cap : ∀ k, 1 ≤ k → k ≤ R → t k ≤ cap k := by
      intro k hk1 hkR
      dsimp [t, cap]
      rw [ite_eq_right (by omega : k ≠ 0)]
      have hnat := hchi k hk1 hkR
      have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul]; norm_num
      rw [← hcast]
      exact_mod_cast hnat
    have hexp_bound : (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) ≤ 17 / 5 := by
      have hrew : (∑ j ∈ Finset.range R, ((s ∩ B j).card : ℝ) * e j) =
          ∑ j ∈ Finset.range R, (t (j + 1) - t j) * e j :=
        Finset.sum_congr rfl fun j hj => by rw [hdiff j (mem_range.mp hj)]
      rw [hrew, habel R hR t ht0]
      have hcmp : t R * e (R - 1) + ∑ j ∈ Finset.range (R - 1), t (j + 1) * (e j - e (j + 1)) ≤
          cap R * e (R - 1) + ∑ j ∈ Finset.range (R - 1), cap (j + 1) * (e j - e (j + 1)) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (ht_le_cap R hR le_rfl) (he_pos _).le)
          (Finset.sum_le_sum fun j hj => ?_)
        have hjR : j + 1 ≤ R := by have := mem_range.mp hj; omega
        exact mul_le_mul_of_nonneg_right (ht_le_cap (j + 1) (by omega) hjR)
          (sub_nonneg.mpr (he_dec j))
      rw [← habel R hR cap hcap0] at hcmp
      have hcap_eval : (∑ j ∈ Finset.range R, (cap (j + 1) - cap j) * e j) =
          e 0 + 2 * ∑ j ∈ Finset.range (R - 1), e (j + 1) := by
        have hR_eq : R = (R - 1) + 1 := by omega
        nth_rw 1 [hR_eq]
        rw [Finset.sum_range_succ', hcap_diff 0, ite_eq_left rfl, one_mul, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcap_diff (j + 1), ite_eq_right (Nat.succ_ne_zero j)]
      rw [hcap_eval, he0] at hcmp
      linarith
    exact hsum_blocks.trans (mul_le_mul_of_nonneg_right hexp_bound hlogz.le)
  have hlog_rhs : (17 / 5 : ℝ) * Real.log z0 = Real.log (z0 ^ (17 / 5 : ℝ)) :=
    (Real.log_rpow (by linarith) (17 / 5 : ℝ)).symm
  rw [hlog_rhs] at hlog_le
  exact (Real.log_le_log_iff hprod_pos (Real.rpow_pos_of_pos (by linarith) _)).mp hlog_le

/-! #### Combining identity for disjoint prime sets P1 and P2 -/

private lemma combine_ring_ineq {a1m a1p a2 x y : ℝ}
    (hx : a1m ≤ x ∧ x ≤ a1p) (hy : a2 ≤ y) (h1p : 0 ≤ a1p) (hy1 : y ≤ 1) :
    a1m + a1p * (a2 - 1) ≤ x * y := by
  have hid : x * y - (a1m + a1p * (a2 - 1)) =
      (x - a1m) + (a1p - x) * (1 - y) + a1p * (y - a2) := by ring
  have hnn : 0 ≤ (x - a1m) + (a1p - x) * (1 - y) + a1p * (y - a2) := by
    exact add_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      (mul_nonneg h1p (by linarith))
  linarith

private lemma prime_dvd_prod_mem {p : ℕ} (hp : Nat.Prime p) (u : Finset ℕ)
    (h : p ∣ ∏ q ∈ u, q) : ∃ q ∈ u, p ∣ q := by
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨q, hq, hqd⟩ := ih h2
      exact ⟨q, mem_insert_of_mem hq, hqd⟩

private noncomputable def combWeight (P1 P2 : Finset ℕ) (r R : ℕ) (B : ℕ → Finset ℕ) (d : ℕ) : ℝ :=
  if Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2 then
    let s1 := d.primeFactors ∩ P1
    let s2 := d.primeFactors ∩ P2
    if s2 = ∅ then
      if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0
    else
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
      (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)
  else 0

private lemma abs_combWeight_le_one (P1 P2 : Finset ℕ) (r R : ℕ) (B : ℕ → Finset ℕ) (d : ℕ) :
    |combWeight P1 P2 r R B d| ≤ 1 := by
  unfold combWeight
  dsimp only
  split_ifs <;> simp

private lemma combWeight_support_prod {P1 P2 : Finset ℕ} {r R : ℕ} {B : ℕ → Finset ℕ} {d : ℕ}
    (h1 : combWeight P1 P2 r R B d ≠ 0) :
    Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2 ∧
    (d.primeFactors ∩ P1).card ≤ 2 * r + 2 ∧
    chiBrun R B (d.primeFactors ∩ P2) := by
  unfold combWeight at h1
  dsimp only at h1
  by_cases hsq : Squarefree d ∧ d.primeFactors ⊆ P1 ∪ P2
  · rw [ite_eq_left hsq] at h1
    by_cases hs2 : d.primeFactors ∩ P2 = ∅
    · rw [ite_eq_left hs2] at h1
      by_cases hc1 : (d.primeFactors ∩ P1).card ≤ 2 * r + 1
      · refine ⟨hsq.1, hsq.2, by omega, ?_⟩
        rw [hs2]
        intro k hk1 _
        simp
      · rw [ite_eq_right hc1] at h1; exact False.elim (h1 rfl)
    · rw [ite_eq_right hs2] at h1
      by_cases hc2 : (d.primeFactors ∩ P1).card ≤ 2 * r + 2
      · by_cases hchi : chiBrun R B (d.primeFactors ∩ P2)
        · exact ⟨hsq.1, hsq.2, hc2, hchi⟩
        · rw [ite_eq_right hchi, mul_zero] at h1; exact False.elim (h1 rfl)
      · rw [ite_eq_right hc2, zero_mul] at h1; exact False.elim (h1 rfl)
  · rw [ite_eq_right hsq] at h1; exact False.elim (h1 rfl)

private lemma sum_combWeight_divisors {P1 P2 : Finset ℕ}
    (hdisj : Disjoint P1 P2)
    (hP1 : ∀ p ∈ P1, Nat.Prime p) (hP2 : ∀ p ∈ P2, Nat.Prime p)
    {r R : ℕ} {B : ℕ → Finset ℕ}
    (hU : P2 = blockUnion B R)
    (hord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    {Dset : Finset ℕ} (hD : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset)
    {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) ≤
      if m.primeFactors ∩ (P1 ∪ P2) = ∅ then 1 else 0 := by
  let m1 := m.primeFactors ∩ P1
  let m2 := m.primeFactors ∩ P2
  let fpair : Finset ℕ × Finset ℕ → ℝ := fun s =>
    if s.2 = ∅ then (if s.1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s.1.card else 0)
    else (if s.1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s.1.card else 0) *
         (if chiBrun R B s.2 then (-1 : ℝ) ^ s.2.card else 0)
  have hsum_eq :
      (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) =
      ∑ s ∈ m1.powerset ×ˢ m2.powerset, fpair s := by
    let active := Dset.filter (fun d => d ∣ m ∧ combWeight P1 P2 r R B d ≠ 0)
    have hact_eq : (∑ d ∈ Dset.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) =
        ∑ d ∈ active, combWeight P1 P2 r R B d := by
      have h1 : active = (Dset.filter (fun d => d ∣ m)).filter (fun d => combWeight P1 P2 r R B d ≠ 0) := by
        ext d; simp [active, and_assoc]
      symm
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : combWeight P1 P2 r R B d ≠ 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact (not_ne_iff.mp h).symm
    let Sprod := (m1.powerset ×ˢ m2.powerset).filter (fun s => fpair s ≠ 0)
    have hprod_eq : (∑ s ∈ m1.powerset ×ˢ m2.powerset, fpair s) = ∑ s ∈ Sprod, fpair s := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : fpair s ≠ 0
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact (not_ne_iff.mp h).symm
    rw [hact_eq, hprod_eq]
    refine Finset.sum_bij (fun d _ => (d.primeFactors ∩ P1, d.primeFactors ∩ P2)) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨_, hdm, hne⟩ := mem_filter.mp hd
      have hsup := combWeight_support_prod hne
      have hpf_sub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdm hm.ne'
      have hval : combWeight P1 P2 r R B d = fpair (d.primeFactors ∩ P1, d.primeFactors ∩ P2) := by
        unfold combWeight
        dsimp only [fpair]
        rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
      refine mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_powerset.mpr
        (Finset.inter_subset_inter_right hpf_sub), mem_powerset.mpr (Finset.inter_subset_inter_right hpf_sub)⟩,
        hval ▸ hne⟩
    · intro d1 hd1 d2 hd2 heq
      have hsup1 := combWeight_support_prod (mem_filter.mp hd1).2.2
      have hsup2 := combWeight_support_prod (mem_filter.mp hd2).2.2
      have hpf1 : d1.primeFactors = (d1.primeFactors ∩ P1) ∪ (d1.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup1.2.1]
      have hpf2 : d2.primeFactors = (d2.primeFactors ∩ P1) ∪ (d2.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup2.2.1]
      have hpf_eq : d1.primeFactors = d2.primeFactors := by
        rw [hpf1, hpf2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      rw [← Nat.prod_primeFactors_of_squarefree hsup1.1, ← Nat.prod_primeFactors_of_squarefree hsup2.1,
        hpf_eq]
    · intro s hs
      obtain ⟨hsp, hne⟩ := mem_filter.mp hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hsp
      have hs1_sub : s.1 ⊆ m1 := mem_powerset.mp hs1
      have hs2_sub : s.2 ⊆ m2 := mem_powerset.mp hs2
      let u := s.1 ∪ s.2
      let d := ∏ p ∈ u, p
      have hu_prime : ∀ p ∈ u, Nat.Prime p := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · exact hP1 p (mem_inter.mp (hs1_sub h)).2
        · exact hP2 p (mem_inter.mp (hs2_sub h)).2
      have hd_pf : d.primeFactors = u := Nat.primeFactors_prod hu_prime
      have hd_sq : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpd : p ∣ ∏ q ∈ u, q := (dvd_mul_left p p).trans hp2
        have hpu : p ∈ u := by
          have := Nat.mem_primeFactors.mpr ⟨hp, hpd, (Finset.prod_pos fun q hq => (hu_prime q hq).pos).ne'⟩
          rwa [hd_pf] at this
        have hmul : ∏ q ∈ u, q = p * ∏ q ∈ u.erase p, q :=
          (Finset.mul_prod_erase u (fun x => x) hpu).symm
        dsimp only [d] at hp2
        rw [hmul] at hp2
        have hp_div : p ∣ ∏ q ∈ u.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
        obtain ⟨q, hq, hpq⟩ := prime_dvd_prod_mem hp (u.erase p) hp_div
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hu_prime q (Finset.mem_of_mem_erase hq))).mp hpq
        exact (Finset.mem_erase.mp hq).1 hqp.symm
      have hu_sub_P : u ⊆ P1 ∪ P2 :=
        Finset.union_subset_union (hs1_sub.trans Finset.inter_subset_right)
          (hs2_sub.trans Finset.inter_subset_right)
      have hu_i1 : u ∩ P1 = s.1 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hs1_sub.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.symm.mono_left (hs2_sub.trans Finset.inter_subset_right)),
          Finset.union_empty]
      have hu_i2 : u ∩ P2 = s.2 := by
        rw [Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr (hs2_sub.trans Finset.inter_subset_right),
          Finset.disjoint_iff_inter_eq_empty.mp
            (hdisj.mono_left (hs1_sub.trans Finset.inter_subset_right)),
          Finset.empty_union]
      have hcw_eq : combWeight P1 P2 r R B d = fpair s := by
        unfold combWeight
        dsimp only [fpair]
        rw [hd_pf, ite_eq_left ⟨hd_sq, hu_sub_P⟩, hu_i1, hu_i2]
      have hdm : d ∣ m := by
        have hu_m : u ⊆ m.primeFactors :=
          Finset.union_subset (hs1_sub.trans Finset.inter_subset_left)
            (hs2_sub.trans Finset.inter_subset_left)
        have h1 : (∏ p ∈ u, p) ∣ (∏ p ∈ m.primeFactors, p) :=
          Finset.prod_dvd_prod_of_subset u m.primeFactors id hu_m
        exact h1.trans (Nat.prod_primeFactors_dvd m)
      refine ⟨d, mem_filter.mpr ⟨hD d (hcw_eq ▸ hne), hdm, hcw_eq ▸ hne⟩, ?_⟩
      rw [hd_pf, hu_i1, hu_i2]
    · intro d hd
      have hsup := combWeight_support_prod (mem_filter.mp hd).2.2
      unfold combWeight
      dsimp only [fpair]
      rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
  rw [hsum_eq, Finset.sum_product]
  let a1m : ℝ := ∑ s1 ∈ m1.powerset.filter (fun s1 => s1.card ≤ 2 * r + 1), (-1 : ℝ) ^ s1.card
  let a1p : ℝ := ∑ s1 ∈ m1.powerset.filter (fun s1 => s1.card ≤ 2 * r + 2), (-1 : ℝ) ^ s1.card
  let a2 : ℝ := ∑ s2 ∈ m2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card
  have hfactor : (∑ s1 ∈ m1.powerset, ∑ s2 ∈ m2.powerset, fpair (s1, s2)) =
      a1m + a1p * (a2 - 1) := by
    have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
    have hinner (s1 : Finset ℕ) :
        (∑ s2 ∈ m2.powerset, fpair (s1, s2)) =
        (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0) +
        (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) * (a2 - 1) := by
      have h0mem : (∅ : Finset ℕ) ∈ m2.powerset := mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase _ _ h0mem]
      dsimp only [fpair]
      rw [ite_eq_left rfl]
      congr 1
      have hsum_er : (∑ s2 ∈ m2.powerset.erase ∅,
          if s2 = ∅ then (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0)
          else (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
               (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)) =
        (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
        (∑ s2 ∈ m2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s2 hs2 => ?_
        rw [ite_eq_right (Finset.mem_erase.mp hs2).1]
      rw [hsum_er]
      congr 1
      have ha2_eq : a2 = 1 + ∑ s2 ∈ m2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0 := by
        dsimp [a2]
        rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left hchi0]
        simp
      linarith
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
    rfl
  rw [hfactor]
  let x : ℝ := if m1 = ∅ then 1 else 0
  let y : ℝ := if m2 = ∅ then 1 else 0
  have h1m : a1m ≤ x := by
    have hb := (bonferroni_ineq m1 (fun _ => (1 : ℝ)) (fun _ _ => ⟨by norm_num, le_rfl⟩) (2 * r + 1)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have htr : truncSum m1 (fun _ => (1 : ℝ)) (2 * r + 1) = a1m := by
      rw [truncSum_eq_powerset_filter]
      refine Finset.sum_congr rfl fun s _ => by simp
    have hpr : (∏ _p ∈ m1, ((1 : ℝ) - 1)) = x := by
      dsimp [x]
      by_cases h : m1 = ∅
      · rw [h, ite_eq_left rfl, Finset.prod_empty]
      · rw [ite_eq_right h]
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact Finset.prod_eq_zero hp (sub_self 1)
    rw [hpow, htr, hpr] at hb
    linarith
  have h1p : x ≤ a1p := by
    have hb := (bonferroni_ineq m1 (fun _ => (1 : ℝ)) (fun _ _ => ⟨by norm_num, le_rfl⟩) (2 * r + 2)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    have htr : truncSum m1 (fun _ => (1 : ℝ)) (2 * r + 2) = a1p := by
      rw [truncSum_eq_powerset_filter]
      refine Finset.sum_congr rfl fun s _ => by simp
    have hpr : (∏ _p ∈ m1, ((1 : ℝ) - 1)) = x := by
      dsimp [x]
      by_cases h : m1 = ∅
      · rw [h, ite_eq_left rfl, Finset.prod_empty]
      · rw [ite_eq_right h]
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
        exact Finset.prod_eq_zero hp (sub_self 1)
    rw [hpow, htr, hpr] at hb
    linarith
  have ha2 : a2 ≤ y :=
    cumulativeBrun_sieve_le hord m2 (by rw [← hU]; exact Finset.inter_subset_right)
  have hx_nn : 0 ≤ x := by dsimp [x]; split_ifs <;> norm_num
  have hy_le1 : y ≤ 1 := by dsimp [y]; split_ifs <;> norm_num
  have hcomb := combine_ring_ineq ⟨h1m, h1p⟩ ha2 (hx_nn.trans h1p) hy_le1
  have hxy : x * y = if m.primeFactors ∩ (P1 ∪ P2) = ∅ then 1 else 0 := by
    dsimp [x, y, m1, m2]
    rw [Finset.inter_union_distrib_left]
    by_cases h1 : m.primeFactors ∩ P1 = ∅ <;> by_cases h2 : m.primeFactors ∩ P2 = ∅ <;>
      simp [h1, h2]
  rwa [hxy] at hcomb

private lemma sum_combWeight_gTot {P1 P2 : Finset ℕ}
    (hdisj : Disjoint P1 P2)
    (hP1 : ∀ p ∈ P1, Nat.Prime p) (hP2 : ∀ p ∈ P2, Nat.Prime p)
    {r R : ℕ} {B : ℕ → Finset ℕ}
    {Dset : Finset ℕ} (hD : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset) :
    (∑ d ∈ Dset, combWeight P1 P2 r R B d * gTot d) =
      truncSum P1 gTot (2 * r + 2) *
        (∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p) -
      elemSym P1 gTot (2 * r + 2) := by
  let fpair : Finset ℕ × Finset ℕ → ℝ := fun s =>
    if s.2 = ∅ then (if s.1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s.1.card else 0)
    else (if s.1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s.1.card else 0) *
         (if chiBrun R B s.2 then (-1 : ℝ) ^ s.2.card else 0)
  let active := Dset.filter (fun d => combWeight P1 P2 r R B d ≠ 0)
  have hact_eq : (∑ d ∈ Dset, combWeight P1 P2 r R B d * gTot d) =
      ∑ d ∈ active, combWeight P1 P2 r R B d * gTot d := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : combWeight P1 P2 r R B d ≠ 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, not_ne_iff.mp h, zero_mul]
  let Sprod := (P1.powerset ×ˢ P2.powerset).filter (fun s => fpair s ≠ 0)
  have hbij : (∑ d ∈ active, combWeight P1 P2 r R B d * gTot d) =
      ∑ s ∈ Sprod, fpair s * ((∏ p ∈ s.1, gTot p) * (∏ p ∈ s.2, gTot p)) := by
    refine Finset.sum_bij (fun d _ => (d.primeFactors ∩ P1, d.primeFactors ∩ P2)) ?_ ?_ ?_ ?_
    · intro d hd
      have hne := (mem_filter.mp hd).2
      have hsup := combWeight_support_prod hne
      have hval : combWeight P1 P2 r R B d = fpair (d.primeFactors ∩ P1, d.primeFactors ∩ P2) := by
        unfold combWeight
        dsimp only [fpair]
        rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
      exact mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_powerset.mpr Finset.inter_subset_right,
        mem_powerset.mpr Finset.inter_subset_right⟩, hval ▸ hne⟩
    · intro d1 hd1 d2 hd2 heq
      have hsup1 := combWeight_support_prod (mem_filter.mp hd1).2
      have hsup2 := combWeight_support_prod (mem_filter.mp hd2).2
      have hpf1 : d1.primeFactors = (d1.primeFactors ∩ P1) ∪ (d1.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup1.2.1]
      have hpf2 : d2.primeFactors = (d2.primeFactors ∩ P1) ∪ (d2.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup2.2.1]
      have hpf_eq : d1.primeFactors = d2.primeFactors := by
        rw [hpf1, hpf2, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      rw [← Nat.prod_primeFactors_of_squarefree hsup1.1, ← Nat.prod_primeFactors_of_squarefree hsup2.1,
        hpf_eq]
    · intro s hs
      obtain ⟨hsp, hne⟩ := mem_filter.mp hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hsp
      have hs1_sub : s.1 ⊆ P1 := mem_powerset.mp hs1
      have hs2_sub : s.2 ⊆ P2 := mem_powerset.mp hs2
      let u := s.1 ∪ s.2
      let d := ∏ p ∈ u, p
      have hu_prime : ∀ p ∈ u, Nat.Prime p := by
        intro p hp
        rcases mem_union.mp hp with h | h
        · exact hP1 p (hs1_sub h)
        · exact hP2 p (hs2_sub h)
      have hd_pf : d.primeFactors = u := Nat.primeFactors_prod hu_prime
      have hd_sq : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hpd : p ∣ ∏ q ∈ u, q := (dvd_mul_left p p).trans hp2
        have hpu : p ∈ u := by
          have := Nat.mem_primeFactors.mpr ⟨hp, hpd, (Finset.prod_pos fun q hq => (hu_prime q hq).pos).ne'⟩
          rwa [hd_pf] at this
        have hmul : ∏ q ∈ u, q = p * ∏ q ∈ u.erase p, q :=
          (Finset.mul_prod_erase u (fun x => x) hpu).symm
        dsimp only [d] at hp2
        rw [hmul] at hp2
        have hp_div : p ∣ ∏ q ∈ u.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
        obtain ⟨q, hq, hpq⟩ := prime_dvd_prod_mem hp (u.erase p) hp_div
        have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hu_prime q (Finset.mem_of_mem_erase hq))).mp hpq
        exact (Finset.mem_erase.mp hq).1 hqp.symm
      have hu_sub_P : u ⊆ P1 ∪ P2 := Finset.union_subset_union hs1_sub hs2_sub
      have hu_i1 : u ∩ P1 = s.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs1_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hs2_sub),
          Finset.union_empty]
      have hu_i2 : u ∩ P2 = s.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hs2_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hs1_sub),
          Finset.empty_union]
      have hcw_eq : combWeight P1 P2 r R B d = fpair s := by
        unfold combWeight
        dsimp only [fpair]
        rw [hd_pf, ite_eq_left ⟨hd_sq, hu_sub_P⟩, hu_i1, hu_i2]
      refine ⟨d, mem_filter.mpr ⟨hD d (hcw_eq ▸ hne), hcw_eq ▸ hne⟩, ?_⟩
      rw [hd_pf, hu_i1, hu_i2]
    · intro d hd
      have hsup := combWeight_support_prod (mem_filter.mp hd).2
      have hpf : d.primeFactors = (d.primeFactors ∩ P1) ∪ (d.primeFactors ∩ P2) := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsup.2.1]
      have hdisj_d : Disjoint (d.primeFactors ∩ P1) (d.primeFactors ∩ P2) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hgn_eq : gTot d = (∏ p ∈ d.primeFactors ∩ P1, gTot p) * (∏ p ∈ d.primeFactors ∩ P2, gTot p) := by
        have hd_eq : d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsup.1).symm
        nth_rw 1 [hd_eq]
        rw [gTot_prod_primes d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
        nth_rw 1 [hpf]
        exact Finset.prod_union hdisj_d
      rw [hgn_eq]
      congr 1
      unfold combWeight
      dsimp only [fpair]
      rw [ite_eq_left ⟨hsup.1, hsup.2.1⟩]
  have hprod_full :
      (∑ s ∈ Sprod, fpair s * ((∏ p ∈ s.1, gTot p) * (∏ p ∈ s.2, gTot p))) =
      ∑ s ∈ P1.powerset ×ˢ P2.powerset, fpair s * ((∏ p ∈ s.1, gTot p) * (∏ p ∈ s.2, gTot p)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : fpair s ≠ 0
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, not_ne_iff.mp h, zero_mul]
  rw [hact_eq, hbij, hprod_full, Finset.sum_product]
  let M1m := truncSum P1 gTot (2 * r + 1)
  let M1p := truncSum P1 gTot (2 * r + 2)
  let M2 := ∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p
  have hchi0 : chiBrun R B ∅ := by intro k hk1 _; simp
  have h0mem : (∅ : Finset ℕ) ∈ P2.powerset := mem_powerset.mpr (Finset.empty_subset _)
  have hinner (s1 : Finset ℕ) :
      (∑ s2 ∈ P2.powerset, fpair (s1, s2) * ((∏ p ∈ s1, gTot p) * (∏ p ∈ s2, gTot p))) =
      (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gTot p else 0) +
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gTot p else 0) * (M2 - 1) := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    dsimp only [fpair]
    rw [ite_eq_left rfl, Finset.prod_empty, mul_one]
    have hfirst : (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0) * (∏ p ∈ s1, gTot p) =
        if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gTot p else 0 := by
      split_ifs <;> ring
    rw [hfirst]
    congr 1
    have her : (∑ s2 ∈ P2.powerset.erase ∅,
        (if s2 = ∅ then (if s1.card ≤ 2 * r + 1 then (-1 : ℝ) ^ s1.card else 0)
         else (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card else 0) *
              (if chiBrun R B s2 then (-1 : ℝ) ^ s2.card else 0)) *
        ((∏ p ∈ s1, gTot p) * (∏ p ∈ s2, gTot p))) =
      (if s1.card ≤ 2 * r + 2 then (-1 : ℝ) ^ s1.card * ∏ p ∈ s1, gTot p else 0) *
      (∑ s2 ∈ P2.powerset.erase ∅, if chiBrun R B s2 then (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s2 hs2 => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hs2).1]
      split_ifs <;> ring
    rw [her]
    congr 1
    have hM2_eq : M2 = 1 + ∑ s2 ∈ P2.powerset.erase ∅,
        if chiBrun R B s2 then (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p else 0 := by
      dsimp [M2]
      rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ h0mem, ite_eq_left hchi0]
      simp
    linarith
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  rw [← truncSum_eq_powerset_filter, ← truncSum_eq_powerset_filter]
  have hdiff : M1p - M1m = elemSym P1 gTot (2 * r + 2) := by
    dsimp [M1p, M1m]
    unfold truncSum
    rw [show 2 * r + 2 + 1 = (2 * r + 1 + 1) + 1 by ring, Finset.sum_range_succ]
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    rw [hpow, one_mul]
    ring
  change M1m + M1p * (M2 - 1) = M1p * M2 - elemSym P1 gTot (2 * r + 2)
  linarith

private noncomputable def eExp (j : ℕ) : ℝ :=
  if j = 0 then 1 else (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1)

private lemma eExp_pos (j : ℕ) : 0 < eExp j := by
  unfold eExp
  split_ifs <;> positivity

private lemma eExp_dec (j : ℕ) : eExp (j + 1) ≤ eExp j := by
  cases j with
  | zero => unfold eExp; norm_num
  | succ j =>
    unfold eExp
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ]
    have hnn : 0 ≤ (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ j := by positivity
    linarith

private lemma eExp_mono {j1 j2 : ℕ} (h : j1 ≤ j2) : eExp j2 ≤ eExp j1 := by
  induction j2, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (eExp_dec k).trans ih

private lemma eExp_sum_le (m : ℕ) :
    (∑ j ∈ Finset.range m, eExp (j + 1)) ≤ 6 / 5 := by
  have hrew : (∑ j ∈ Finset.range m, eExp (j + 1)) =
      (12 / 25 : ℝ) * ∑ j ∈ Finset.range m, (3 / 5 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold eExp
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [hrew, geom_sum_eq (by norm_num : (3 / 5 : ℝ) ≠ 1)]
  have hnn : 0 ≤ (3 / 5 : ℝ) ^ m := by positivity
  have h1 : ((3 / 5 : ℝ) ^ m - 1) / ((3 / 5 : ℝ) - 1) ≤ 5 / 2 := by
    have heq : ((3 / 5 : ℝ) ^ m - 1) / ((3 / 5 : ℝ) - 1) = (5 / 2 : ℝ) * (1 - (3 / 5 : ℝ) ^ m) := by
      ring
    rw [heq]
    linarith
  linarith

private lemma inv_factorial_le_exp_div_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg hkpos.le (k + 1)
    have hle := Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hkpos.le i) (Nat.cast_nonneg _))
      (mem_range.mpr (Nat.lt_succ_self k))
    exact hle.trans hsum
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at hterm
  rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hkpos k), one_mul]
  have hmul := mul_le_mul_of_nonneg_right hterm (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ))
  have hcancel : (k : ℝ) ^ k / (k.factorial : ℝ) * (k.factorial : ℝ) = (k : ℝ) ^ k :=
    div_mul_cancel₀ _ (by positivity)
  linarith

end SieveWeights

/-! ### Section 4: Arithmetic sieve bridge and Bombieri-Vinogradov reduction -/

section ArithmeticBridge

private lemma sifted_sum_le_card_mul_log_add_gap {N H : ℕ}
    (hN : 100 ≤ N) (hEven : Even N) (hHN : H ≤ N)
    (hz3 : 3 ≤ ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊) :
    let H' : ℕ := min H (N - 2)
    let z0 : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
    let Pall : Finset ℕ := (Finset.range (z0 + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N)
    let target : Finset ℕ :=
      (Finset.Icc 0 (0 + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
        ∀ q ∈ (N - p).primeFactors, N < q ^ 10)
    (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
        ArithmeticFunction.vonMangoldt n) ≤
      (target.card : ℝ) * Real.log (N : ℝ) +
        (Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ)) := by
  intro H' z0 Pall target
  let S := (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅)
  let S_pr := S.filter Nat.Prime
  let S_pp := S.filter (fun n => ¬ Nat.Prime n)
  have hdisj : Disjoint S_pr S_pp := by
    refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : S_pr ∪ S_pp = S := by
    ext n
    simp only [S_pr, S_pp, mem_union, mem_filter]
    tauto
  have hsub_pr : S_pr ⊆ target := by
    intro n hn
    obtain ⟨hnS, hpr⟩ := mem_filter.mp hn
    obtain ⟨hnI, hemp⟩ := mem_filter.mp hnS
    obtain ⟨hzn, hnH'⟩ := mem_Ioc.mp hnI
    have hnH : n ≤ H := hnH'.trans (min_le_left _ _)
    have hnN2 : n ≤ N - 2 := hnH'.trans (min_le_right _ _)
    have hnN : n ≤ N := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩, hpr, by omega, ?_⟩
    intro q hq
    have hq_pr : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hq_dvd : q ∣ N - n := (Nat.mem_primeFactors.mp hq).2.1
    have hn_ne2 : n ≠ 2 := by omega
    have hn_odd : Odd n := hpr.odd_of_ne_two hn_ne2
    have hsub_odd : Odd (N - n) := by
      obtain ⟨k, hk⟩ := hEven
      obtain ⟨m, hm⟩ := hn_odd
      exact ⟨k - m - 1, by omega⟩
    have hq_ne2 : q ≠ 2 := by
      intro hq2
      subst hq2
      obtain ⟨t, ht⟩ := hsub_odd
      obtain ⟨u, hu⟩ := hq_dvd
      omega
    have hq2 : 2 < q := by have := hq_pr.two_le; omega
    by_contra hle
    push Not at hle
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hq_le_rpow : (q : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
      by_contra hgt
      push Not at hgt
      have h1 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 10 < (q : ℝ) ^ 10 :=
        pow_lt_pow_left₀ hgt (Real.rpow_nonneg hNpos.le _) (by decide)
      have h2 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have h3 : (q : ℝ) ^ 10 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have hq_le_z0 : q ≤ z0 := Nat.le_floor hq_le_rpow
    by_cases hqN : q ∣ N
    · have hq_n : q ∣ n := by
        obtain ⟨a, ha⟩ := hqN
        obtain ⟨b, hb⟩ := hq_dvd
        refine ⟨a - b, ?_⟩
        rw [Nat.mul_sub, ← ha, ← hb]
        omega
      have hqn_eq : q = n := (Nat.prime_dvd_prime_iff_eq hq_pr hpr).mp hq_n
      omega
    · have hq_Pall : q ∈ Pall :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), hq_pr, hq2, hqN⟩
      have hmem : q ∈ (N - n).primeFactors ∩ Pall := mem_inter.mpr ⟨hq, hq_Pall⟩
      rw [hemp] at hmem
      exact notMem_empty q hmem
  have hpr_le : (∑ n ∈ S_pr, ArithmeticFunction.vonMangoldt n) ≤
      (target.card : ℝ) * Real.log (N : ℝ) := by
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    calc
      (∑ n ∈ S_pr, ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ S_pr, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
          have hnI := (mem_filter.mp (mem_filter.mp hn).1).1
          have hnlo := (mem_Ioc.mp hnI).1
          have hnhi := (mem_Ioc.mp hnI).2
          have h2 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
              (by exact_mod_cast (show n ≤ N by
                have := hnhi.trans (min_le_right _ _); omega))
          exact h1.trans h2
      _ ≤ ∑ _n ∈ target, Real.log (N : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_pr (fun _ _ _ => hlogN_nn)
      _ = (target.card : ℝ) * Real.log (N : ℝ) := by simp
  have hpp_le : (∑ n ∈ S_pp, ArithmeticFunction.vonMangoldt n) ≤
      Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    obtain ⟨hnS, hnot⟩ := mem_filter.mp hn
    have hnI := (mem_filter.mp hnS).1
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnI
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi⟩, hnot⟩
  change (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) ≤ _
  rw [← hunion, Finset.sum_union hdisj]
  exact add_le_add hpr_le hpp_le

private lemma sifted_sum_ge_sieve_main_sub_err {N H' z0 D_lim : ℕ}
    (hN2 : 2 ≤ N) (hzH : z0 ≤ H') (hH'N : H' ≤ N - 2)
    (Pall : Finset ℕ) (lam : ℕ → ℝ)
    (habs : ∀ d ∈ (Finset.Icc 1 D_lim).filter (fun d => d.Coprime N), |lam d| ≤ 1)
    (hsieve : ∀ m : ℕ, 0 < m →
      (∑ d ∈ ((Finset.Icc 1 D_lim).filter (fun d => d.Coprime N)).filter (fun d => d ∣ m), lam d) ≤
        if m.primeFactors ∩ Pall = ∅ then 1 else 0) :
    let Dset_cop : Finset ℕ := (Finset.Icc 1 D_lim).filter (fun d => d.Coprime N)
    (H' : ℝ) * (∑ d ∈ Dset_cop, lam d * gTot d) -
      (∑ d ∈ Finset.Icc 1 D_lim, (OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ)) -
      (D_lim : ℝ) * ((z0 : ℝ) * Real.log (N : ℝ)) ≤
      ∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
        ArithmeticFunction.vonMangoldt n := by
  intro Dset_cop
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hinterchange :
      (∑ d ∈ Dset_cop, lam d *
          (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n)) ≤
      ∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
        ArithmeticFunction.vonMangoldt n := by
    calc
      (∑ d ∈ Dset_cop, lam d *
          (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n))
        = ∑ d ∈ Dset_cop, ∑ n ∈ Finset.Ioc z0 H',
            if d ∣ N - n then ArithmeticFunction.vonMangoldt n * lam d else 0 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
      _ = ∑ n ∈ Finset.Ioc z0 H', ArithmeticFunction.vonMangoldt n *
            (∑ d ∈ Dset_cop.filter (fun d => d ∣ N - n), lam d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter (s := Dset_cop)]
      _ ≤ ∑ n ∈ Finset.Ioc z0 H', ArithmeticFunction.vonMangoldt n *
            (if (N - n).primeFactors ∩ Pall = ∅ then 1 else 0) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnH' := (mem_Ioc.mp hn).2
          exact mul_le_mul_of_nonneg_left (hsieve (N - n) (by omega))
            ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
            ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
  have hper_d : ∀ d ∈ Dset_cop,
      |(∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
          ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d| ≤
        (OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ) + (z0 : ℝ) * Real.log (N : ℝ) := by
    intro d hd
    obtain ⟨hdI, hcop_dN⟩ := mem_filter.mp hd
    have hd_pos : 0 < d := (mem_Icc.mp hdI).1
    let c := Nat.mod N d
    have hc_lt : c < d := Nat.mod_lt N hd_pos
    have hc_cop : c.Coprime d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd c d = Nat.gcd N d := by
        exact (Nat.gcd_rec d N).symm.trans (Nat.gcd_comm d N)
      rw [h1]
      exact Nat.coprime_iff_gcd_eq_one.mp hcop_dN.symm
    have hfilt_eq : (Finset.Ioc z0 H').filter (fun n => d ∣ N - n) =
        ((Finset.Ioc 0 H').filter (fun n => HMod.hMod n d = c)) \
        ((Finset.Ioc 0 z0).filter (fun n => HMod.hMod n d = c)) := by
      ext n
      simp only [mem_filter, Finset.mem_sdiff, mem_Ioc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hdvd⟩
        have hnN : n ≤ N := by omega
        have hmod : HMod.hMod n d = c := (Nat.modEq_iff_dvd' hnN).mpr hdvd
        exact ⟨⟨⟨by omega, hhi⟩, hmod⟩, fun h => by omega⟩
      · rintro ⟨⟨⟨_, hhi⟩, hmod⟩, hnot⟩
        have hlo : z0 < n := by
          by_contra hle
          push Not at hle
          exact hnot ⟨⟨by omega, hle⟩, hmod⟩
        have hnN : n ≤ N := by omega
        exact ⟨⟨hlo, hhi⟩, (Nat.modEq_iff_dvd' hnN).mp hmod⟩
    have hsub_z : (Finset.Ioc 0 z0).filter (fun n => HMod.hMod n d = c) ⊆
        (Finset.Ioc 0 H').filter (fun n => HMod.hMod n d = c) := by
      intro n hn
      obtain ⟨hnI, hmod⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hnI
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi.trans hzH⟩, hmod⟩
    have hsplit_sum :
        (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n), ArithmeticFunction.vonMangoldt n) =
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt H' d c -
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt z0 d c := by
      rw [hfilt_eq]
      unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
      rw [eq_sub_iff_add_eq]
      exact Finset.sum_sdiff hsub_z
    have hbv := OAI.LargePrimeGaps.endpointClassError_le H' hc_lt hc_cop
    have hsmall_nn : 0 ≤ OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt z0 d c := by
      unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
      exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hsmall_le :
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt z0 d c ≤
          (z0 : ℝ) * Real.log (N : ℝ) := by
      unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
      calc
        _ ≤ ∑ n ∈ Finset.Ioc 0 z0, ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ ∑ _n ∈ Finset.Ioc 0 z0, Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
            have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n)
            have h2 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by exact_mod_cast hlo) (by exact_mod_cast (show n ≤ N by omega))
            exact h1.trans h2
        _ = (z0 : ℝ) * Real.log (N : ℝ) := by simp [Nat.card_Ioc]
    have hg_eq : (H' : ℝ) * gTot d = (H' : ℝ) / (d.totient : ℝ) := by
      unfold gTot; ring
    rw [hsplit_sum, hg_eq]
    have hrew :
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt H' d c -
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt z0 d c -
        (H' : ℝ) / (d.totient : ℝ) =
        (OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt H' d c -
          (H' : ℝ) / (d.totient : ℝ)) -
        OAI.LargePrimeGaps.residuePrefix ArithmeticFunction.vonMangoldt z0 d c := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (add_le_add hbv ((abs_of_nonneg hsmall_nn).le.trans hsmall_le))
  have hsum_diff :
      |(∑ d ∈ Dset_cop, lam d *
          (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n)) -
        (H' : ℝ) * (∑ d ∈ Dset_cop, lam d * gTot d)| ≤
      (∑ d ∈ Finset.Icc 1 D_lim, (OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ)) +
      (D_lim : ℝ) * ((z0 : ℝ) * Real.log (N : ℝ)) := by
    have hrew :
        (∑ d ∈ Dset_cop, lam d *
          (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n)) -
        (H' : ℝ) * (∑ d ∈ Dset_cop, lam d * gTot d) =
        ∑ d ∈ Dset_cop, lam d *
          ((∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew]
    calc
      |∑ d ∈ Dset_cop, lam d *
          ((∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
            ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d)|
        ≤ ∑ d ∈ Dset_cop, |lam d *
            ((∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
              ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Dset_cop,
            ((OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ) + (z0 : ℝ) * Real.log (N : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          have h1 : |lam d| * |(∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
              ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d| ≤
            1 * |(∑ n ∈ (Finset.Ioc z0 H').filter (fun n => d ∣ N - n),
              ArithmeticFunction.vonMangoldt n) - (H' : ℝ) * gTot d| :=
            mul_le_mul_of_nonneg_right (habs d hd) (abs_nonneg _)
          rw [one_mul] at h1
          exact h1.trans (hper_d d hd)
      _ = (∑ d ∈ Dset_cop, (OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ)) +
            (Dset_cop.card : ℝ) * ((z0 : ℝ) * Real.log (N : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ d ∈ Finset.Icc 1 D_lim, (OAI.LargePrimeGaps.endpointError (H' : ℝ) d : ℝ)) +
            (D_lim : ℝ) * ((z0 : ℝ) * Real.log (N : ℝ)) := by
          refine add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun d _ _ => (OAI.LargePrimeGaps.endpointError (H' : ℝ) d).coe_nonneg))
            (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hlogN_nn))
          have hcard : Dset_cop.card ≤ D_lim := by
            have h1 := Finset.card_le_card (Finset.filter_subset (fun d : ℕ => d.Coprime N) (Finset.Icc 1 D_lim))
            simpa [Nat.card_Icc] using h1
          exact_mod_cast hcard
  have hlow := (abs_le.mp hsum_diff).1
  linarith

end ArithmeticBridge

/-! ### Section 5: Sieve parameter assembly and main theorem -/

section Assembly

open OAI.LargePrimeGaps

private lemma sieve_support_in_Dset
    {N H' R r : ℕ} {L z w0 : ℝ} {zcut : ℕ → ℝ} {P1 P2 : Finset ℕ} {B : ℕ → Finset ℕ}
    (hN1 : 1 ≤ N)
    (hL_eq : L = Real.log (N : ℝ))
    (hz_gt1 : 1 < z) (hz_le : z ≤ (N : ℝ) ^ (101 / 1000 : ℝ))
    (hH'_ge : (N : ℝ) ^ (816 / 1000 : ℝ) ≤ (H' : ℝ))
    (hw0_eq : w0 = L ^ 10) (hw0_ge : 1000000 ≤ w0)
    (hlogL_ge2 : 2 ≤ Real.log L)
    (hsmall_sup : 32 * 10 * (Real.log L) ^ 2 ≤ (1 / 100 : ℝ) * L)
    (hr_eq : r = 5 * ⌈Real.log L⌉₊ + 5)
    (hR1 : 1 ≤ R)
    (hP_disj : Disjoint P1 P2)
    (hP1_lt : ∀ p ∈ P1, (p : ℝ) < w0)
    (hP1_ncop : ∀ p ∈ P1, Nat.Prime p ∧ ¬ p ∣ N)
    (hP2_ncop : ∀ p ∈ P2, Nat.Prime p ∧ ¬ p ∣ N)
    (hP2_eq_U : P2 = blockUnion B R)
    (hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (hB_hi : ∀ j < R, ∀ p ∈ B j, p ∈ P2 ∧ (p : ℝ) < zcut j)
    (hzcut_eq : ∀ j, zcut j = z ^ (eExp j)) :
    ∀ d, combWeight P1 P2 r R B d ≠ 0 →
      d ∈ (Finset.Icc 1 ⌊(H' : ℝ) ^ (48 / 100 : ℝ)⌋₊).filter (fun d => d.Coprime N) := by
  intro d hd
  obtain ⟨hsq, hpf, hs1c, hs2chi⟩ := combWeight_support_prod hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hw0_pos : 0 < w0 := by linarith
  let s1 := d.primeFactors ∩ P1
  let s2 := d.primeFactors ∩ P2
  have hpf_u : d.primeFactors = s1 ∪ s2 := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hpf]
  have hdisj_d : Disjoint s1 s2 :=
    hP_disj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hd_nat_prod : d = ∏ p ∈ d.primeFactors, p :=
    (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hd_cop : d.Coprime N := by
    rw [hd_nat_prod]
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hpu := hpf hp
    rcases mem_union.mp hpu with h1 | h2
    · exact (hP1_ncop p h1).1.coprime_iff_not_dvd.mpr (hP1_ncop p h1).2
    · exact (hP2_ncop p h2).1.coprime_iff_not_dvd.mpr (hP2_ncop p h2).2
  have hd_prod : (d : ℝ) = (∏ p ∈ s1, (p : ℝ)) * (∏ p ∈ s2, (p : ℝ)) := by
    have hnat : d = (∏ p ∈ s1, p) * (∏ p ∈ s2, p) := by
      rw [← Finset.prod_union hdisj_d, ← hpf_u]
      exact hd_nat_prod
    rw [hnat]
    push_cast
    rfl
  have hs1_le : (∏ p ∈ s1, (p : ℝ)) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (∏ p ∈ s1, (p : ℝ)) ≤ w0 ^ s1.card := by
      calc
        (∏ p ∈ s1, (p : ℝ)) ≤ ∏ _p ∈ s1, w0 :=
          prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _)
            (fun p hp => (hP1_lt p (mem_inter.mp hp).2).le)
        _ = w0 ^ s1.card := by simp
    have h2 : w0 ^ s1.card ≤ w0 ^ (2 * r + 2) :=
      pow_le_pow_right₀ (by linarith) hs1c
    have h3 : w0 ^ (2 * r + 2) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos hw0_pos _) (Real.rpow_pos_of_pos hNpos _),
        Real.log_pow, Real.log_rpow hNpos, ← hL_eq]
      have hlw : Real.log w0 = 10 * Real.log L := by
        rw [hw0_eq, Real.log_pow]; norm_num
      rw [hlw]
      have hr_le : ((2 * r + 2 : ℕ) : ℝ) ≤ 32 * Real.log L := by
        rw [hr_eq]
        have hc : (⌈Real.log L⌉₊ : ℝ) < Real.log L + 1 := Nat.ceil_lt_add_one (by linarith)
        push_cast
        linarith
      have hnn : 0 ≤ 10 * Real.log L := by positivity
      have hmul := mul_le_mul_of_nonneg_right hr_le hnn
      linarith [hmul, hsmall_sup, show 32 * Real.log L * (10 * Real.log L) =
        32 * 10 * (Real.log L) ^ 2 by ring]
    exact h1.trans (h2.trans h3)
  have hs2_le : (∏ p ∈ s2, (p : ℝ)) ≤ (N : ℝ) ^ (35 / 100 : ℝ) := by
    have hs2U : s2 ⊆ blockUnion B R := by rw [← hP2_eq_U]; exact Finset.inter_subset_right
    have hchi_b := chiBrun_prod_le hR1 hB_ord hz_gt1
      eExp rfl eExp_pos eExp_dec (eExp_sum_le (R - 1))
      (fun j hj p hp => ⟨(hP2_ncop p (hB_hi j hj p hp).1).1.one_le,
        by rw [← hzcut_eq j]; exact (hB_hi j hj p hp).2.le⟩)
      hs2U hs2chi
    have hzpow : z ^ (17 / 5 : ℝ) ≤ (N : ℝ) ^ (35 / 100 : ℝ) := by
      calc
        z ^ (17 / 5 : ℝ) ≤ ((N : ℝ) ^ (101 / 1000 : ℝ)) ^ (17 / 5 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hz_le (by norm_num)
        _ = (N : ℝ) ^ (1717 / 5000 : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (N : ℝ) ^ (35 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    exact hchi_b.trans hzpow
  have hd_le_H' : (d : ℝ) ≤ (H' : ℝ) ^ (48 / 100 : ℝ) := by
    rw [hd_prod]
    have hmul := mul_le_mul hs1_le hs2_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.rpow_nonneg hNpos.le _)
    have hadd : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (35 / 100 : ℝ) = (N : ℝ) ^ (36 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [hadd] at hmul
    have hcmp : (N : ℝ) ^ (36 / 100 : ℝ) ≤ (H' : ℝ) ^ (48 / 100 : ℝ) := by
      calc
        (N : ℝ) ^ (36 / 100 : ℝ) ≤ (N : ℝ) ^ ((816 / 1000 : ℝ) * (48 / 100 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
        _ = ((N : ℝ) ^ (816 / 1000 : ℝ)) ^ (48 / 100 : ℝ) := by
          rw [Real.rpow_mul hNpos.le]
        _ ≤ (H' : ℝ) ^ (48 / 100 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hH'_ge (by norm_num)
    exact hmul.trans hcmp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, Nat.le_floor hd_le_H'⟩, hd_cop⟩

private lemma sieve_main_term_lower
    {R r : ℕ} {CM xM Csm L z w0 : ℝ} {zcut : ℕ → ℝ}
    {Pall P1 P2 Dset : Finset ℕ} {B : ℕ → Finset ℕ}
    (hCM : 0 < CM) (hLpos : 0 < L) (hlogL_ge2 : 2 ≤ Real.log L)
    (hz_gt1 : 1 < z)
    (hw0_eq : w0 = L ^ 10) (hw0_ge : 1000000 ≤ w0)
    (hxm_le : xM + 1 ≤ w0 ^ (3 / 5 : ℝ)) (hw35_ge : (1000000 : ℝ) ≤ w0 ^ (3 / 5 : ℝ))
    (hsm_log : Csm + 2 * Real.log (10 * Real.log L) ≤ Real.log L)
    (hslack : CM / (Real.log (w0 ^ (3 / 5 : ℝ))) ^ 2 + 1 / w0 ^ (3 / 5 : ℝ) + 40 / w0 ≤ 2 / 1000)
    (hMert : ∀ a b : ℝ, xM ≤ a → a ≤ b →
      (∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b),
        (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log b / Real.log a) + CM / (Real.log a) ^ 2 + 1 / a)
    (hsm_bound : ∀ w : ℝ, xM + 1 ≤ w →
      (∑ p ∈ (Finset.range (⌊w⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < w),
        (2 : ℝ) / (p : ℝ)) ≤ Csm + 2 * Real.log (Real.log w))
    (hzcut_eq : ∀ k, zcut k = z ^ (eExp k))
    (hR_ge2 : 2 ≤ R) (hzcut_R_ge : w0 ^ (3 / 5 : ℝ) < zcut R)
    (hr_eq : r = 5 * ⌈Real.log L⌉₊ + 5)
    (hP_disj : Disjoint P1 P2) (hP_union : P1 ∪ P2 = Pall)
    (hP1_lt : ∀ p ∈ P1, (p : ℝ) < w0) (hP2_ge : ∀ p ∈ P2, w0 ≤ (p : ℝ))
    (hP1_info : ∀ p ∈ P1, Nat.Prime p ∧ 2 < p)
    (hP2_info : ∀ p ∈ P2, Nat.Prime p ∧ 2 < p)
    (hP2_eq_U : P2 = blockUnion B R)
    (hB_def : ∀ k, B k = P2.filter (fun p : ℕ => zcut (k + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut k))
    (hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p)
    (hsupport : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset) :
    (1 / 20 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) - 1 / L ^ 10 ≤
      ∑ d ∈ Dset, combWeight P1 P2 r R B d * gTot d := by
  have hz_pos : 0 < z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos hz_gt1
  have hw0_pos : 0 < w0 := by linarith
  have hsum_eq := sum_combWeight_gTot hP_disj (fun p hp => (hP1_info p hp).1)
    (fun p hp => (hP2_info p hp).1) hsupport
  have hP1_g : ∀ p ∈ P1, 0 ≤ gTot p ∧ gTot p ≤ 1 := by
    intro p hp
    have hb := gTot_prime_bounds (hP1_info p hp).1 (hP1_info p hp).2
    exact ⟨hb.1, by linarith [hb.2.1]⟩
  have hP2_g : ∀ p ∈ P2, 0 ≤ gTot p ∧ gTot p ≤ 1 / 2 := by
    intro p hp
    have hb := gTot_prime_bounds (hP2_info p hp).1 (hP2_info p hp).2
    exact ⟨hb.1, hb.2.1⟩
  have hblock_est : ∀ j < R,
      (∑ p ∈ B j, (gTot p + 2 * (gTot p) ^ 2)) ≤
        Real.log (Real.log (zcut j) / Real.log (zcut (j + 1))) + 2 / 1000 := by
    intro j hj
    have hsum_pt : (∑ p ∈ B j, (gTot p + 2 * (gTot p) ^ 2)) ≤
        (∑ p ∈ B j, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ B j, (10 : ℝ) / (p : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ p ∈ B j, ((1 : ℝ) / (p : ℝ) + 10 / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hB_def j] at hp
          have hp2 := (mem_filter.mp hp).1
          exact (gTot_prime_bounds (hP2_info p hp2).1 (hP2_info p hp2).2).2.2.2
        _ = _ := Finset.sum_add_distrib
    have hmono_R : eExp R ≤ eExp (j + 1) := eExp_mono hj
    have hz_ge_R : zcut R ≤ zcut (j + 1) := by
      rw [hzcut_eq R, hzcut_eq (j + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hmono_R
    have hinv_p : (∑ p ∈ B j, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (zcut j) / Real.log (zcut (j + 1))) +
        CM / (Real.log (zcut (j + 1))) ^ 2 + 1 / zcut (j + 1) := by
      have hsub : B j ⊆ (Finset.range (⌊zcut j⌋₊ + 1)).filter
          (fun p => Nat.Prime p ∧ zcut (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut j) := by
        intro p hp
        rw [hB_def j] at hp
        obtain ⟨hp2, hlo, hhi⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_floor hhi.le; omega),
          (hP2_info p hp2).1, hlo, hhi⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hsub (fun _ _ _ => by positivity)
      have hz_ge_xM : xM ≤ zcut (j + 1) := by linarith [hzcut_R_ge, hz_ge_R, hxm_le]
      have hz_le : zcut (j + 1) ≤ zcut j := by
        rw [hzcut_eq (j + 1), hzcut_eq j]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (eExp_dec j)
      exact h1.trans (hMert (zcut (j + 1)) (zcut j) hz_ge_xM hz_le)
    have hsq_p : (∑ p ∈ B j, (10 : ℝ) / (p : ℝ) ^ 2) ≤ 40 / w0 := by
      have h1 : (∑ p ∈ B j, (10 : ℝ) / (p : ℝ) ^ 2) = 10 * ∑ p ∈ B j, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]
      let m : ℕ := ⌊w0⌋₊
      have hm1e6 : 1000000 ≤ m := Nat.le_floor hw0_ge
      have hm2 : 2 ≤ m := by omega
      have htail := sum_inv_sq_tail m hm2 (B j) (fun p hp => by
        rw [hB_def j] at hp
        exact Nat.floor_le_of_le (hP2_ge p (mem_filter.mp hp).1))
      have hwm : w0 ≤ 2 * (m : ℝ) := by
        have hlt : w0 < (m : ℝ) + 1 := Nat.lt_floor_add_one w0
        have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hcmp : (2 : ℝ) / (m : ℝ) ≤ 4 / w0 := by
        rw [div_le_div_iff₀ hm_pos hw0_pos]; linarith
      have h10 := mul_le_mul_of_nonneg_left (htail.trans hcmp) (by norm_num : (0 : ℝ) ≤ 10)
      linarith [h10, show (10 : ℝ) * (4 / w0) = 40 / w0 by ring]
    have hz_ge_w35 : w0 ^ (3 / 5 : ℝ) ≤ zcut (j + 1) := hzcut_R_ge.le.trans hz_ge_R
    have hw35_pos : 0 < w0 ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hw0_pos _
    have hlog_w35_pos : 0 < Real.log (w0 ^ (3 / 5 : ℝ)) := Real.log_pos (by linarith)
    have hcm_le : CM / (Real.log (zcut (j + 1))) ^ 2 ≤ CM / (Real.log (w0 ^ (3 / 5 : ℝ))) ^ 2 :=
      div_le_div_of_nonneg_left hCM.le (pow_pos hlog_w35_pos 2)
        (pow_le_pow_left₀ hlog_w35_pos.le (Real.log_le_log hw35_pos hz_ge_w35) 2)
    have hinv_le : 1 / zcut (j + 1) ≤ 1 / w0 ^ (3 / 5 : ℝ) :=
      one_div_le_one_div_of_le hw35_pos hz_ge_w35
    linarith [hsum_pt, hinv_p, hsq_p, hcm_le, hinv_le, hslack]
  have hlog_zcut (k : ℕ) : Real.log (zcut k) = eExp k * Real.log z := by
    rw [hzcut_eq k, Real.log_rpow hz_pos]
  have hnum := numerical_exp_bounds
  have hratio0 : Real.log (zcut 0) / Real.log (zcut 1) = 25 / 12 := by
    rw [hlog_zcut 0, hlog_zcut 1]
    have he0 : eExp 0 = 1 := by unfold eExp; simp
    have he1 : eExp 1 = 12 / 25 := by unfold eExp; norm_num
    rw [he0, he1, div_eq_iff (by positivity)]
    ring
  have hratiok : ∀ j, 1 ≤ j → Real.log (zcut j) / Real.log (zcut (j + 1)) = 5 / 3 := by
    intro j hj
    rw [hlog_zcut j, hlog_zcut (j + 1)]
    have hej : eExp j = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1) := by
      unfold eExp; rw [ite_eq_right (by omega : j ≠ 0)]
    have hej1 : eExp (j + 1) = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ (j - 1) * (3 / 5 : ℝ) := by
      unfold eExp
      rw [ite_eq_right (by omega : j + 1 ≠ 0)]
      have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hej, hej1, div_eq_iff (by positivity)]
    ring
  have hB0_sum : (∑ p ∈ B 0, gTot p) ≤ 736 / 1000 := by
    have h1 := hblock_est 0 (by omega)
    rw [hratio0] at h1
    have hle : (∑ p ∈ B 0, gTot p) ≤ ∑ p ∈ B 0, (gTot p + 2 * (gTot p) ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (gTot p)]
    linarith [hle, h1, hnum.1]
  have hBk_sum : ∀ j, 1 ≤ j → j < R → (∑ p ∈ B j, gTot p) ≤ 513 / 1000 := by
    intro j hj1 hjR
    have h1 := hblock_est j hjR
    rw [hratiok j hj1] at h1
    have hle : (∑ p ∈ B j, gTot p) ≤ ∑ p ∈ B j, (gTot p + 2 * (gTot p) ^ 2) :=
      Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (gTot p)]
    linarith [hle, h1, hnum.2.1]
  have hV0_bound : (∏ p ∈ B 0, (1 - gTot p)⁻¹) ≤ (25 / 12 : ℝ) * (1003 / 1000) := by
    have h1 : (∏ p ∈ B 0, (1 - gTot p)⁻¹) ≤
        ∏ p ∈ B 0, Real.exp (gTot p + 2 * (gTot p) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => inv_nonneg.mpr ?_) (fun p hp => ?_)
      · have hp2 : p ∈ P2 := by rw [hB_def 0] at hp; exact (mem_filter.mp hp).1
        linarith [(hP2_g p hp2).2]
      · have hp2 : p ∈ P2 := by rw [hB_def 0] at hp; exact (mem_filter.mp hp).1
        exact inv_one_sub_le_exp (hP2_g p hp2).1 (hP2_g p hp2).2
    rw [← Real.exp_sum] at h1
    have h2 := hblock_est 0 (by omega)
    rw [hratio0] at h2
    calc
      (∏ p ∈ B 0, (1 - gTot p)⁻¹)
        ≤ Real.exp (Real.log (25 / 12 : ℝ) + 2 / 1000) := h1.trans (Real.exp_le_exp.mpr h2)
      _ = (25 / 12 : ℝ) * Real.exp (2 / 1000) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ (25 / 12 : ℝ) * (1003 / 1000) :=
          mul_le_mul_of_nonneg_left hnum.2.2.1 (by norm_num)
  have hVk_bound : ∀ j, 1 ≤ j → j < R →
      (∏ p ∈ B j, (1 - gTot p)⁻¹) ≤ (5 / 3 : ℝ) * (1003 / 1000) := by
    intro j hj1 hjR
    have h1 : (∏ p ∈ B j, (1 - gTot p)⁻¹) ≤
        ∏ p ∈ B j, Real.exp (gTot p + 2 * (gTot p) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => inv_nonneg.mpr ?_) (fun p hp => ?_)
      · have hp2 : p ∈ P2 := by rw [hB_def j] at hp; exact (mem_filter.mp hp).1
        linarith [(hP2_g p hp2).2]
      · have hp2 : p ∈ P2 := by rw [hB_def j] at hp; exact (mem_filter.mp hp).1
        exact inv_one_sub_le_exp (hP2_g p hp2).1 (hP2_g p hp2).2
    rw [← Real.exp_sum] at h1
    have h2 := hblock_est j hjR
    rw [hratiok j hj1] at h2
    calc
      (∏ p ∈ B j, (1 - gTot p)⁻¹)
        ≤ Real.exp (Real.log (5 / 3 : ℝ) + 2 / 1000) := h1.trans (Real.exp_le_exp.mpr h2)
      _ = (5 / 3 : ℝ) * Real.exp (2 / 1000) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ (5 / 3 : ℝ) * (1003 / 1000) :=
          mul_le_mul_of_nonneg_left hnum.2.2.1 (by norm_num)
  have hM2_low : (1 / 20 : ℝ) * (∏ p ∈ P2, (1 - gTot p)) ≤
      ∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p := by
    rw [hP2_eq_U]
    exact cumulativeBrun_main_lower hB_ord gTot
      (fun _ => div_nonneg (by norm_num) (Nat.cast_nonneg _))
      (fun p hp => (hP2_g p (hP2_eq_U.symm ▸ hp)).2)
      hB0_sum hBk_sum hV0_bound hVk_bound
  have hM1p_low : (∏ p ∈ P1, (1 - gTot p)) ≤ truncSum P1 gTot (2 * r + 2) := by
    have hb := (bonferroni_ineq P1 gTot hP1_g (2 * r + 2)).1
    have hpow : (-1 : ℝ) ^ (2 * r + 2) = 1 := by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; norm_num
    rw [hpow, one_mul] at hb
    linarith
  have hBonf_err : elemSym P1 gTot (2 * r + 2) ≤ 1 / L ^ 10 := by
    have hS1_le : (∑ p ∈ P1, gTot p) ≤ Real.log L := by
      have hsub : P1 ⊆ (Finset.range (⌊w0⌋₊ + 1)).filter
          (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < w0) := by
        intro p hp
        have hpw := hP1_lt p hp
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_floor hpw.le; omega),
          (hP1_info p hp).1, (hP1_info p hp).2, hpw⟩
      have hw_ge_xM : xM + 1 ≤ w0 :=
        hxm_le.trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
      have hlw : Real.log w0 = 10 * Real.log L := by
        rw [hw0_eq, Real.log_pow]; norm_num
      calc
        (∑ p ∈ P1, gTot p)
          ≤ ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum fun p hp => (gTot_prime_bounds (hP1_info p hp).1 (hP1_info p hp).2).2.2.1
        _ ≤ ∑ p ∈ (Finset.range (⌊w0⌋₊ + 1)).filter
              (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < w0), (2 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Csm + 2 * Real.log (Real.log w0) := hsm_bound w0 hw_ge_xM
        _ = Csm + 2 * Real.log (10 * Real.log L) := by rw [hlw]
        _ ≤ Real.log L := hsm_log
    let k := 2 * r + 2
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hk_ge : 10 * Real.log L ≤ (k : ℝ) := by
      dsimp [k]
      rw [hr_eq]
      have hc : Real.log L ≤ (⌈Real.log L⌉₊ : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have h1 := elemSym_le_pow_div_fact P1 gTot (fun p hp => (hP1_g p hp).1) k
    have h2 : (∑ p ∈ P1, gTot p) ^ k / (k.factorial : ℝ) ≤
        (Real.log L) ^ k * ((Real.exp 1 / (k : ℝ)) ^ k) := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul
        (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => (hP1_g p hp).1) hS1_le k)
        (inv_factorial_le_exp_div_pow k hk1)
        (by positivity) (pow_nonneg (by linarith) k)
    have h3 : Real.log L * (Real.exp 1 / (k : ℝ)) ≤ Real.exp (-1) := by
      have he2 : Real.exp 1 * Real.exp 1 ≤ 10 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      rw [Real.exp_neg, ← one_div, mul_div_assoc', div_le_div_iff₀ hkpos (Real.exp_pos 1)]
      have hmul : Real.log L * (Real.exp 1 * Real.exp 1) ≤ Real.log L * 10 :=
        mul_le_mul_of_nonneg_left he2 (by linarith)
      linarith [hmul, hk_ge]
    have h4 : (Real.log L) ^ k * (Real.exp 1 / (k : ℝ)) ^ k ≤ (Real.exp (-1)) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h3 k
    have h5 : (Real.exp (-1)) ^ k ≤ 1 / L ^ 10 := by
      rw [← Real.exp_nat_mul, show (k : ℝ) * (-1) = -(k : ℝ) by ring]
      have hle : -(k : ℝ) ≤ -(10 * Real.log L) := by linarith
      have hexp_eq : Real.exp (-(10 * Real.log L)) = 1 / L ^ 10 := by
        rw [Real.exp_neg, ← one_div,
          show (10 : ℝ) * Real.log L = ((10 : ℕ) : ℝ) * Real.log L by norm_num,
          Real.exp_nat_mul, Real.exp_log hLpos]
      rw [← hexp_eq]
      exact Real.exp_le_exp.mpr hle
    exact h1.trans (h2.trans (h4.trans h5))
  have hV1_nn : 0 ≤ ∏ p ∈ P1, (1 - gTot p) :=
    Finset.prod_nonneg fun p hp => by linarith [(hP1_g p hp).2]
  have hV2_nn : 0 ≤ ∏ p ∈ P2, (1 - gTot p) :=
    Finset.prod_nonneg fun p hp => by linarith [(hP2_g p hp).2]
  have hprod_mul : (1 / 20 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) ≤
      truncSum P1 gTot (2 * r + 2) *
        (∑ s2 ∈ P2.powerset.filter (chiBrun R B), (-1 : ℝ) ^ s2.card * ∏ p ∈ s2, gTot p) := by
    rw [← hP_union, Finset.prod_union hP_disj]
    have hstep1 := mul_le_mul hM1p_low hM2_low (mul_nonneg (by norm_num) hV2_nn)
      (hV1_nn.trans hM1p_low)
    linarith [show (1 / 20 : ℝ) * ((∏ p ∈ P1, (1 - gTot p)) * (∏ p ∈ P2, (1 - gTot p))) =
      (∏ p ∈ P1, (1 - gTot p)) * ((1 / 20 : ℝ) * (∏ p ∈ P2, (1 - gTot p))) by ring]
  rw [hsum_eq]
  linarith

private lemma rough_zero_thresholds (CM xM zM Csm M_BV x_BV c_main : ℝ)
    (hCM : 0 < CM) :
    ∃ x3 : ℕ, ∀ N : ℕ, x3 ≤ N →
      (100000 ≤ N ∧
        max 100 (max (Real.exp 2) (max (40 / c_main + 1) (80 * (32 * M_BV + 3) / c_main + 1))) ≤
          Real.log (N : ℝ)) ∧
      (max 100 zM ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
        (2 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) ∧
        max 4 x_BV ≤ (N : ℝ) ^ (816 / 1000 : ℝ) ∧
        (Real.log (N : ℝ)) ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ)) ∧
      (max (1000000 : ℝ) (xM + 1) ≤ ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ) ∧
        10 * Real.log (Real.log (N : ℝ)) < (12 / 25 : ℝ) * (1 / 10 : ℝ) * Real.log (N : ℝ) ∧
        32 * 10 * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (1 / 100 : ℝ) * Real.log (N : ℝ)) ∧
      (Csm + 2 * Real.log (10 * Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) ∧
        CM / (Real.log (((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ))) ^ 2 +
          1 / ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ) +
          40 / (Real.log (N : ℝ)) ^ 10 ≤ 2 / 1000) := by
  have hlog_tend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hloglog_tend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  have hEv1 : ∀ᶠ N : ℕ in atTop,
      100000 ≤ N ∧
      max 100 (max (Real.exp 2) (max (40 / c_main + 1) (80 * (32 * M_BV + 3) / c_main + 1))) ≤
        Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (100000 : ℕ),
      hlog_tend.eventually_ge_atTop
        (max 100 (max (Real.exp 2) (max (40 / c_main + 1) (80 * (32 * M_BV + 3) / c_main + 1))))] with N h1 h2
    exact ⟨h1, h2⟩
  have hEv2 : ∀ᶠ N : ℕ in atTop,
      max 100 zM ≤ (N : ℝ) ^ (1 / 10 : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) ∧
      max 4 x_BV ≤ (N : ℝ) ^ (816 / 1000 : ℝ) ∧
      (Real.log (N : ℝ)) ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 1000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (816 / 1000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 816 / 1000)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h4 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ ((6 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_log_rpow_le_rpow _ (by norm_num))
    filter_upwards [h1.eventually_ge_atTop (max 100 zM),
      h2.eventually_ge_atTop 2, h3.eventually_ge_atTop (max 4 x_BV), h4] with N a1 a2 a3 a4
    refine ⟨a1, a2, a3, ?_⟩
    simpa [Real.rpow_natCast] using a4
  have hEv3 : ∀ᶠ N : ℕ in atTop,
      max (1000000 : ℝ) (xM + 1) ≤ ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ) ∧
      10 * Real.log (Real.log (N : ℝ)) < (12 / 25 : ℝ) * (1 / 10 : ℝ) * Real.log (N : ℝ) ∧
      32 * 10 * (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (1 / 100 : ℝ) * Real.log (N : ℝ) := by
    have hw : Tendsto (fun N : ℕ => ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
        ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hlog_tend)
    have hl1 : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ (1 : ℝ) ≤ y ^ (1 / 4 : ℝ) :=
      eventually_log_rpow_le_rpow 1 (by norm_num)
    have hl2 : ∀ᶠ y : ℝ in atTop, (Real.log y) ^ (2 : ℝ) ≤ y ^ (1 / 2 : ℝ) :=
      eventually_log_rpow_le_rpow 2 (by norm_num)
    have hy1 : ∀ᶠ y : ℝ in atTop, (40000 : ℝ) ≤ y ^ (1 / 2 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 40000
    filter_upwards [hw.eventually_ge_atTop (max (1000000 : ℝ) (xM + 1)),
      hlog_tend.eventually (hl1.and (hl2.and (hy1.and (eventually_ge_atTop (4 : ℝ)))))] with N h1 h
    obtain ⟨a1, a2, a3, a4⟩ := h
    have hypos : 0 < Real.log (N : ℝ) := by linarith
    have hlog1 : Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
      rwa [Real.rpow_one] at a1
    have hlog2 : (Real.log (Real.log (N : ℝ))) ^ 2 ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa [Real.rpow_natCast] using a2
    have hy_sq : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) = Real.log (N : ℝ) := by
      rw [← Real.rpow_add hypos]; norm_num
    have hy_14 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h40k : 40000 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
      calc 40000 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right a3 (Real.rpow_nonneg hypos.le _)
        _ = Real.log (N : ℝ) := hy_sq
    have hy_pos12 : 0 < (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hypos _
    refine ⟨h1, ?_, ?_⟩
    · have h10 : 10 * Real.log (Real.log (N : ℝ)) ≤ 10 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hlog1.trans hy_14) (by norm_num)
      have hmul : (12 / 25 : ℝ) * (1 / 10 : ℝ) * (40000 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
          (12 / 25 : ℝ) * (1 / 10 : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left h40k (by norm_num)
      linarith only [h10, hmul, hy_pos12]
    · have h320 : 32 * 10 * (Real.log (Real.log (N : ℝ))) ^ 2 ≤
          320 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (by norm_num : (0 : ℝ) ≤ 320)
        linarith only [this]
      have h400 : 400 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 / 100 : ℝ) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left h40k (by norm_num : (0 : ℝ) ≤ 1 / 100)
        linarith only [this]
      linarith only [h320, h400, hy_pos12]
  have hEv4 : ∀ᶠ N : ℕ in atTop,
      Csm + 2 * Real.log (10 * Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) ∧
      CM / (Real.log (((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ))) ^ 2 +
        1 / ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ) +
        40 / (Real.log (N : ℝ)) ^ 10 ≤ 2 / 1000 := by
    have hlogu : ∀ᶠ u : ℝ in atTop, Csm + 2 * Real.log (10 * u) ≤ u := by
      have h1 : ∀ᶠ u : ℝ in atTop, (Real.log u) ^ (1 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        eventually_log_rpow_le_rpow 1 (by norm_num)
      have h2 : ∀ᶠ u : ℝ in atTop, (4 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 4
      have h3 : ∀ᶠ u : ℝ in atTop, 2 * (Csm + 2 * Real.log 10) + 2 ≤ u :=
        eventually_ge_atTop _
      filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℝ)] with u hu1 hu2 hu3 hu_one
      have hupos : 0 < u := by linarith
      rw [Real.log_mul (by norm_num) hupos.ne']
      have hlu : Real.log u ≤ u ^ (1 / 2 : ℝ) := by rwa [Real.rpow_one] at hu1
      have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
        rw [← Real.rpow_add hupos]; norm_num
      have h4u : 4 * u ^ (1 / 2 : ℝ) ≤ u := by
        calc 4 * u ^ (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hu2 (Real.rpow_nonneg hupos.le _)
          _ = u := hsq
      have h4lu : 4 * Real.log u ≤ u :=
        (mul_le_mul_of_nonneg_left hlu (by norm_num : (0 : ℝ) ≤ 4)).trans h4u
      have hcomb : 2 * (Csm + 2 * (Real.log 10 + Real.log u)) + 2 ≤ u + u := by
        calc
          2 * (Csm + 2 * (Real.log 10 + Real.log u)) + 2
            = (2 * (Csm + 2 * Real.log 10) + 2) + 4 * Real.log u := by ring
          _ ≤ u + u := add_le_add hu3 h4lu
      linarith only [hcomb]
    have hw1 : Tendsto (fun N : ℕ => ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp
        ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hlog_tend)
    have hw2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 10) atTop atTop :=
      (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hlog_tend
    have hw3 : Tendsto (fun N : ℕ =>
        (Real.log (((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ))) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp hw1)
    filter_upwards [hloglog_tend.eventually hlogu,
      hw1.eventually_ge_atTop 2000, hw2.eventually_ge_atTop 80000,
      hw3.eventually_ge_atTop (2000 * CM)] with N hlu a1 a2 a3
    refine ⟨hlu, ?_⟩
    have ht1 : CM / (Real.log (((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ))) ^ 2 ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have ht2 : 1 / ((Real.log (N : ℝ)) ^ 10) ^ (3 / 5 : ℝ) ≤ 1 / 2000 :=
      one_div_le_one_div_of_le (by norm_num) a1
    have ht3 : 40 / (Real.log (N : ℝ)) ^ 10 ≤ 1 / 2000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  exact eventually_atTop.mp (hEv1.and (hEv2.and (hEv3.and hEv4)))

private lemma rough_zero_error_sum {N H' : ℕ} {M_BV x_BV c_main L : ℝ}
    (hN1 : 1 ≤ N) (hL_eq : L = Real.log (N : ℝ)) (hLpos : 0 < L) (hL100 : (100 : ℝ) ≤ L)
    (hM_BV : 0 < M_BV) (hc_main : 0 < c_main)
    (hL_c2 : 80 * (32 * M_BV + 3) / c_main + 1 ≤ L)
    (hL6 : L ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hH'_ge_816 : (N : ℝ) ^ (816 / 1000 : ℝ) ≤ (H' : ℝ))
    (hH'_ge_4 : (4 : ℝ) ≤ (H' : ℝ)) (hH'_ge_xBV : x_BV ≤ (H' : ℝ))
    (hH'_le_N : (H' : ℝ) ≤ (N : ℝ))
    (hx_BV : ∀ b : ℝ, x_BV ≤ b →
      (∑ q ∈ Finset.Icc 1 ⌊b ^ (48 / 100 : ℝ)⌋₊, (endpointError b q : ℝ)) ≤
        M_BV * b * (Real.log b) ^ (-(5 : ℝ)))
    (V : ℝ) (hV_base : c_main / L ≤ V) :
    let D_lim : ℕ := ⌊(H' : ℝ) ^ (48 / 100 : ℝ)⌋₊
    let z0 : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
    (∑ d ∈ Finset.Icc 1 D_lim, (endpointError (H' : ℝ) d : ℝ)) +
      (D_lim : ℝ) * ((z0 : ℝ) * L) +
      (Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ)) ≤
      (1 / 80 : ℝ) * V * (H' : ℝ) := by
  intro D_lim z0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hH'_pos : (0 : ℝ) < (H' : ℝ) := by linarith
  have hlogH'_lo : (1 / 2 : ℝ) * L ≤ Real.log (H' : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hH'_ge_816
    rw [Real.log_rpow hNpos, ← hL_eq] at h
    linarith
  have hlogH'_hi : Real.log (H' : ℝ) ≤ L := by
    rw [hL_eq]; exact Real.log_le_log hH'_pos hH'_le_N
  have hlogH'_pos : 0 < Real.log (H' : ℝ) := by linarith
  have hBV_err : (∑ d ∈ Finset.Icc 1 D_lim, (endpointError (H' : ℝ) d : ℝ)) ≤
      32 * M_BV * (H' : ℝ) / L ^ 5 := by
    have h1 := hx_BV (H' : ℝ) hH'_ge_xBV
    have hlog5 : (Real.log (H' : ℝ)) ^ (-(5 : ℝ)) ≤ 32 / L ^ 5 := by
      rw [Real.rpow_neg hlogH'_pos.le, show (Real.log (H' : ℝ)) ^ (5 : ℝ) = (Real.log (H' : ℝ)) ^ 5 by
        exact_mod_cast Real.rpow_natCast (Real.log (H' : ℝ)) 5, ← one_div]
      rw [div_le_div_iff₀ (pow_pos hlogH'_pos 5) (pow_pos hLpos 5), one_mul]
      have hp5 := pow_le_pow_left₀ (by positivity) hlogH'_lo 5
      rw [mul_pow] at hp5
      norm_num at hp5
      linarith
    calc
      (∑ d ∈ Finset.Icc 1 D_lim, (endpointError (H' : ℝ) d : ℝ))
        ≤ M_BV * (H' : ℝ) * (Real.log (H' : ℝ)) ^ (-(5 : ℝ)) := h1
      _ ≤ M_BV * (H' : ℝ) * (32 / L ^ 5) :=
          mul_le_mul_of_nonneg_left hlog5 (by positivity)
      _ = 32 * M_BV * (H' : ℝ) / L ^ 5 := by ring
  have hH'68_bound : (H' : ℝ) ^ (68 / 100 : ℝ) * L ≤ (H' : ℝ) / L ^ 5 := by
    rw [le_div_iff₀ (pow_pos hLpos 5)]
    have hL6_H' : L ^ 6 ≤ (H' : ℝ) ^ (32 / 100 : ℝ) := by
      calc
        L ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hL6
        _ ≤ (N : ℝ) ^ ((816 / 1000 : ℝ) * (32 / 100 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
        _ = ((N : ℝ) ^ (816 / 1000 : ℝ)) ^ (32 / 100 : ℝ) := by
            rw [Real.rpow_mul hNpos.le]
        _ ≤ (H' : ℝ) ^ (32 / 100 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hH'_ge_816 (by norm_num)
    have hpow6 : (H' : ℝ) ^ (68 / 100 : ℝ) * L * L ^ 5 = (H' : ℝ) ^ (68 / 100 : ℝ) * L ^ 6 := by ring
    rw [hpow6]
    calc
      (H' : ℝ) ^ (68 / 100 : ℝ) * L ^ 6
        ≤ (H' : ℝ) ^ (68 / 100 : ℝ) * (H' : ℝ) ^ (32 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hL6_H' (Real.rpow_nonneg hH'_pos.le _)
      _ = (H' : ℝ) := by rw [← Real.rpow_add hH'_pos]; norm_num
  have hSmall_err : (D_lim : ℝ) * ((z0 : ℝ) * L) ≤ (H' : ℝ) / L ^ 5 := by
    have hD_le : (D_lim : ℝ) ≤ (H' : ℝ) ^ (48 / 100 : ℝ) := Nat.floor_le (by positivity)
    have hz_le_H'20 : (z0 : ℝ) ≤ (H' : ℝ) ^ (20 / 100 : ℝ) := by
      calc
        (z0 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (N : ℝ) ^ ((816 / 1000 : ℝ) * (20 / 100 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
        _ = ((N : ℝ) ^ (816 / 1000 : ℝ)) ^ (20 / 100 : ℝ) := by
            rw [Real.rpow_mul hNpos.le]
        _ ≤ (H' : ℝ) ^ (20 / 100 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hH'_ge_816 (by norm_num)
    have hmul : (D_lim : ℝ) * (z0 : ℝ) ≤ (H' : ℝ) ^ (68 / 100 : ℝ) := by
      calc
        (D_lim : ℝ) * (z0 : ℝ)
          ≤ (H' : ℝ) ^ (48 / 100 : ℝ) * (H' : ℝ) ^ (20 / 100 : ℝ) :=
            mul_le_mul hD_le hz_le_H'20 (Nat.cast_nonneg _) (Real.rpow_nonneg hH'_pos.le _)
        _ = (H' : ℝ) ^ (68 / 100 : ℝ) := by rw [← Real.rpow_add hH'_pos]; norm_num
    have hstep : (D_lim : ℝ) * ((z0 : ℝ) * L) ≤ (H' : ℝ) ^ (68 / 100 : ℝ) * L := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul hLpos.le
    exact hstep.trans hH'68_bound
  have hGap_err : Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ) ≤ 2 * (H' : ℝ) / L ^ 5 := by
    have h1 := Chebyshev.psi_sub_theta_le (show (1 : ℝ) ≤ (H' : ℝ) by linarith)
    have hsq : Real.sqrt (H' : ℝ) ≤ (H' : ℝ) ^ (68 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : 2 * Real.sqrt (H' : ℝ) * Real.log (H' : ℝ) ≤ 2 * ((H' : ℝ) ^ (68 / 100 : ℝ) * L) := by
      have := mul_le_mul hsq hlogH'_hi hlogH'_pos.le (Real.rpow_nonneg hH'_pos.le _)
      linarith only [this]
    have h3 : 2 * ((H' : ℝ) ^ (68 / 100 : ℝ) * L) ≤ 2 * ((H' : ℝ) / L ^ 5) :=
      mul_le_mul_of_nonneg_left hH'68_bound (by norm_num)
    have h4 : 2 * ((H' : ℝ) / L ^ 5) = 2 * (H' : ℝ) / L ^ 5 := by ring
    linarith only [h1, h2, h3, h4]
  have hTot_err : (32 * M_BV + 3) * (H' : ℝ) / L ^ 5 ≤ (1 / 80 : ℝ) * V * (H' : ℝ) := by
    have hL4 : 80 * (32 * M_BV + 3) / c_main ≤ L ^ 4 :=
      (show 80 * (32 * M_BV + 3) / c_main ≤ L by linarith).trans
        (le_self_pow₀ (by linarith) (by decide))
    have hcoef : (32 * M_BV + 3) / L ^ 5 ≤ (1 / 80 : ℝ) * (c_main / L) := by
      rw [show (1 / 80 : ℝ) * (c_main / L) = c_main / (80 * L) by ring,
        div_le_div_iff₀ (pow_pos hLpos 5) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL4 hc_main.le
      have hsimp : c_main * (80 * (32 * M_BV + 3) / c_main) = 80 * (32 * M_BV + 3) := by
        field_simp [hc_main.ne']
      rw [hsimp] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hLpos.le
      have hpow5 : L ^ 4 * L = L ^ 5 := by rw [← pow_succ]
      linarith only [hmul2, hpow5]
    have hstep1 : (32 * M_BV + 3) / L ^ 5 ≤ (1 / 80 : ℝ) * V :=
      hcoef.trans (mul_le_mul_of_nonneg_left hV_base (by norm_num))
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 hH'_pos.le
    have hrew : (32 * M_BV + 3) / L ^ 5 * (H' : ℝ) = (32 * M_BV + 3) * (H' : ℝ) / L ^ 5 := by ring
    linarith only [hstep2, hrew]
  have hSum_eq :
      32 * M_BV * (H' : ℝ) / L ^ 5 + (H' : ℝ) / L ^ 5 + 2 * (H' : ℝ) / L ^ 5 =
      (32 * M_BV + 3) * (H' : ℝ) / L ^ 5 := by ring
  linarith only [hBV_err, hSmall_err, hGap_err, hSum_eq, hTot_err]

private lemma main_rough_zero_theorem :
    ∃ x2 : ℝ, (0 : ℝ) < x2 ∧
      ∃ x3 : ℕ,
        ∀ (N H : ℕ),
          x3 ≤ N → Even N → H ≤ N → (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
            let target : Finset ℕ :=
              (Finset.Icc 0 (0 + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
                ∀ q ∈ (N - p).primeFactors, N < q ^ 10)
            let D_N : ℝ :=
              ∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q : ℝ) - 1) / ((q : ℝ) - 2)
            x2 * twinConst * D_N * (H : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (target.card : ℝ) := by
  obtain ⟨CM, hCM, xM, hxM, hMert⟩ := mertens_Ico_upper
  obtain ⟨cM, hcM, zM, hzM, hProd1d⟩ := mertens_1d_prod_lower
  obtain ⟨Csm, _, hsm_bound⟩ := small_primes_sum_bound_1d CM xM hCM hxM hMert
  obtain ⟨M_BV, hM_BV, hBV_ev⟩ := roughFifthBVSubHalf (48 / 100) 5 (by norm_num) (by norm_num)
  obtain ⟨x_BV, hx_BV⟩ := eventually_atTop.mp hBV_ev
  have htC_pos : 0 < twinConst := (twinConst_pos_and_le_prod ∅).1
  let c_main : ℝ := cM * twinConst / 512
  have hc_main : 0 < c_main := by dsimp [c_main]; positivity
  obtain ⟨x3, hx3⟩ := rough_zero_thresholds CM xM zM Csm M_BV x_BV c_main hCM
  refine ⟨cM / 81920, by positivity, x3, fun N H hNx3 hEven hHN hH_ge => ?_⟩
  obtain ⟨⟨hN100k, hLbig⟩, ⟨hNr10, hNr1000, hNr816, hL6⟩,
    ⟨hw35_big, hlogw_lt, hsmall_sup⟩, ⟨hsm_log, hslack⟩⟩ := hx3 N hNx3
  let L : ℝ := Real.log (N : ℝ)
  let H' : ℕ := min H (N - 2)
  let z0 : ℕ := ⌊(N : ℝ) ^ (1 / 10 : ℝ)⌋₊
  let z : ℝ := (z0 : ℝ) + 1
  let w0 : ℝ := L ^ 10
  let r : ℕ := 5 * ⌈Real.log L⌉₊ + 5
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL100 : (100 : ℝ) ≤ L := (le_max_left _ _).trans hLbig
  have hLe2 : Real.exp 2 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hLbig)
  have hL_c1 : 40 / c_main + 1 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
  have hL_c2 : 80 * (32 * M_BV + 3) / c_main + 1 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLbig))
  have hLpos : 0 < L := by linarith
  have hlogL_ge2 : 2 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr hLe2
  have hz0_ge100 : 100 ≤ z0 := Nat.le_floor ((le_max_left _ _).trans hNr10)
  have hz_gt_rpow : (N : ℝ) ^ (1 / 10 : ℝ) < z := Nat.lt_floor_add_one _
  have hz_ge_100 : (100 : ℝ) ≤ z := by linarith [(le_max_left _ _).trans hNr10]
  have hz_ge_zM : zM ≤ z := by linarith [(le_max_right _ _).trans hNr10]
  have hz_pos : 0 < z := by linarith
  have hz_le_rpow : z ≤ (N : ℝ) ^ (101 / 1000 : ℝ) := by
    have hfl : (z0 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hmul : 2 * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hNr1000 (by positivity)
    have hadd : (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) = (N : ℝ) ^ (101 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [hadd] at hmul
    dsimp [z]
    linarith
  have hz_le_N : z ≤ (N : ℝ) :=
    hz_le_rpow.trans (by
      have := Real.rpow_le_rpow_of_exponent_le hN1R (show (101 / 1000 : ℝ) ≤ 1 by norm_num)
      simpa using this)
  have hlogz_le_L : Real.log z ≤ L := Real.log_le_log hz_pos hz_le_N
  have hlogz_gt : (1 / 10 : ℝ) * L < Real.log z := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hNpos _) hz_gt_rpow
    rwa [Real.log_rpow hNpos] at h
  -- Bounds on H'
  have hH_ge_4 : (4 : ℝ) ≤ (H : ℝ) := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) ^ (816 / 1000 : ℝ) := (le_max_left _ _).trans hNr816
    have h2 : (N : ℝ) ^ (816 / 1000 : ℝ) ≤ (N : ℝ) ^ (817 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    linarith
  have hH'_half : (1 / 2 : ℝ) * (H : ℝ) ≤ (H' : ℝ) := by
    have hH4 : 4 ≤ H := by exact_mod_cast hH_ge_4
    have hnat : H ≤ 2 * H' := by dsimp [H']; omega
    have hR : (H : ℝ) ≤ 2 * (H' : ℝ) := by exact_mod_cast hnat
    linarith
  have hH'_ge_816 : (N : ℝ) ^ (816 / 1000 : ℝ) ≤ (H' : ℝ) := by
    have hmul : 2 * (N : ℝ) ^ (816 / 1000 : ℝ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (816 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hNr1000 (by positivity)
    have hadd : (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (816 / 1000 : ℝ) = (N : ℝ) ^ (817 / 1000 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [hadd] at hmul
    linarith
  have hH'_ge_xBV : x_BV ≤ (H' : ℝ) := ((le_max_right _ _).trans hNr816).trans hH'_ge_816
  have hH'_ge_4 : (4 : ℝ) ≤ (H' : ℝ) := ((le_max_left _ _).trans hNr816).trans hH'_ge_816
  have hH'_pos : (0 : ℝ) < (H' : ℝ) := by linarith
  have hH'_le_N : (H' : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show H' ≤ N by dsimp [H']; omega)
  have hz0_le_H' : z0 ≤ H' := by
    have h1 : (z0 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (816 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    exact_mod_cast (h1.trans (h2.trans hH'_ge_816))
  -- Block setup for Cumulative Brun
  have hw0_pos : 0 < w0 := pow_pos hLpos 10
  have hw0_ge : 1000000 ≤ w0 := by
    have h1 : (1000000 : ℝ) ≤ w0 ^ (3 / 5 : ℝ) := (le_max_left _ _).trans hw35_big
    have h2 : (1 : ℝ) ≤ w0 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ L)
    exact h1.trans (Real.rpow_le_self_of_one_le h2 (by norm_num))
  let zcut : ℕ → ℝ := fun j => z ^ (eExp j)
  have hzcut_pos (j : ℕ) : 0 < zcut j := Real.rpow_pos_of_pos hz_pos _
  have hzcut_0 : zcut 0 = z := by simp [zcut, eExp]
  have hlog_zcut (j : ℕ) : Real.log (zcut j) = eExp j * Real.log z := by
    dsimp [zcut]; rw [Real.log_rpow hz_pos]
  have hw0_lt_zcut1 : w0 < zcut 1 := by
    rw [← Real.log_lt_log_iff hw0_pos (hzcut_pos 1), hlog_zcut 1]
    have hlw : Real.log w0 = 10 * Real.log L := by dsimp [w0]; rw [Real.log_pow]; norm_num
    rw [hlw]
    have he1 : eExp 1 = 12 / 25 := by unfold eExp; norm_num
    rw [he1]
    linarith
  have hR_ex : ∃ j : ℕ, 1 ≤ j ∧ zcut j ≤ w0 := by
    have htend : Tendsto (fun j : ℕ => (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ j * Real.log z)
        atTop (nhds 0) := by
      have h0 : Tendsto (fun j : ℕ => (3 / 5 : ℝ) ^ j) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h0.const_mul (12 / 25 : ℝ)).mul_const (Real.log z)
    have hlw_pos : 0 < Real.log w0 := Real.log_pos (by linarith)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually_lt_const hlw_pos)
    refine ⟨M + 1, by omega, ?_⟩
    rw [← Real.log_le_log_iff (hzcut_pos (M + 1)) hw0_pos, hlog_zcut (M + 1)]
    have heq : eExp (M + 1) = (12 / 25 : ℝ) * (3 / 5 : ℝ) ^ M := by unfold eExp; simp
    rw [heq]
    exact (hM M le_rfl).le
  let R : ℕ := Nat.find hR_ex
  have hR_spec : 1 ≤ R ∧ zcut R ≤ w0 := Nat.find_spec hR_ex
  have hR_ge2 : 2 ≤ R := by
    by_contra hlt
    have hR1 : R = 1 := by omega
    have := hR_spec.2
    rw [hR1] at this
    linarith
  have hR_prev : w0 < zcut (R - 1) := by
    have hmin := Nat.find_min hR_ex (show R - 1 < R by omega)
    by_contra hle
    push Not at hle
    exact hmin ⟨by omega, hle⟩
  have hzcut_R_ge : w0 ^ (3 / 5 : ℝ) < zcut R := by
    have hpow : zcut R = (zcut (R - 1)) ^ (3 / 5 : ℝ) := by
      dsimp [zcut]
      rw [← Real.rpow_mul hz_pos.le]
      congr 1
      unfold eExp
      rw [ite_eq_right (by omega : R ≠ 0), ite_eq_right (by omega : R - 1 ≠ 0)]
      have hsub : R - 1 = (R - 1 - 1) + 1 := by omega
      nth_rw 1 [hsub]
      rw [pow_succ]
      ring
    rw [hpow]
    exact Real.rpow_lt_rpow hw0_pos.le hR_prev (by norm_num)
  -- Prime sets Pall, P1, P2, blocks B
  let P_odd : Finset ℕ := (Finset.range (z0 + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  let Pall : Finset ℕ := P_odd.filter (fun p => ¬ p ∣ N)
  let P1 : Finset ℕ := Pall.filter (fun p => (p : ℝ) < w0)
  let P2 : Finset ℕ := Pall.filter (fun p => w0 ≤ (p : ℝ))
  let B : ℕ → Finset ℕ := fun j => P2.filter (fun p => zcut (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < zcut j)
  have hP_disj : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    linarith
  have hP_union : P1 ∪ P2 = Pall := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : (p : ℝ) < w0
      · exact Or.inl ⟨h, hlt⟩
      · push Not at hlt; exact Or.inr ⟨h, hlt⟩
  have hPall_info : ∀ p ∈ Pall, Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N ∧ (p : ℝ) < z := by
    intro p hp
    obtain ⟨hpo, hndvd⟩ := mem_filter.mp hp
    obtain ⟨hr, hpr, hp2⟩ := mem_filter.mp hpo
    have hlt : p < z0 + 1 := mem_range.mp hr
    exact ⟨hpr, hp2, hndvd, by dsimp [z]; exact_mod_cast hlt⟩
  have hB_ord : ∀ j1 j2, j1 < j2 → j2 < R → ∀ p ∈ B j1, ∀ q ∈ B j2, q < p := by
    intro j1 j2 hlt _ p hp q hq
    have hp_lo : zcut (j1 + 1) ≤ (p : ℝ) := (mem_filter.mp hp).2.1
    have hq_hi : (q : ℝ) < zcut j2 := (mem_filter.mp hq).2.2
    have hmono_z : zcut j2 ≤ zcut (j1 + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (eExp_mono hlt)
    exact_mod_cast (lt_of_lt_of_le hq_hi (hmono_z.trans hp_lo))
  have hP2_eq_U : P2 = blockUnion B R := by
    ext p
    simp only [blockUnion, mem_biUnion, mem_range, B, mem_filter]
    constructor
    · intro hp2
      have hpw : w0 ≤ (p : ℝ) := (mem_filter.mp hp2).2
      have hpz : (p : ℝ) < zcut 0 := by
        rw [hzcut_0]; exact (hPall_info p (mem_filter.mp hp2).1).2.2.2
      have hex : ∃ j, j < R ∧ zcut (j + 1) ≤ (p : ℝ) :=
        ⟨R - 1, by omega, by rw [show R - 1 + 1 = R by omega]; exact hR_spec.2.trans hpw⟩
      let j := Nat.find hex
      have hj := Nat.find_spec hex
      refine ⟨j, hj.1, hp2, hj.2, ?_⟩
      by_cases hj0 : j = 0
      · rw [hj0]; exact hpz
      · have hmin := Nat.find_min hex (show j - 1 < j by omega)
        by_contra hge
        push Not at hge
        exact hmin ⟨by omega, by rwa [show j - 1 + 1 = j by omega]⟩
    · rintro ⟨_, _, hp2, _⟩
      exact hp2
  let D_lim : ℕ := ⌊(H' : ℝ) ^ (48 / 100 : ℝ)⌋₊
  let Dset_cop : Finset ℕ := (Finset.Icc 1 D_lim).filter (fun d => d.Coprime N)
  have hsupport : ∀ d, combWeight P1 P2 r R B d ≠ 0 → d ∈ Dset_cop :=
    sieve_support_in_Dset (by omega) rfl (by linarith) hz_le_rpow hH'_ge_816 rfl hw0_ge
      hlogL_ge2 hsmall_sup rfl (by omega) hP_disj
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => let h := hPall_info p (mem_filter.mp hp).1; ⟨h.1, h.2.2.1⟩)
      (fun p hp => let h := hPall_info p (mem_filter.mp hp).1; ⟨h.1, h.2.2.1⟩)
      hP2_eq_U hB_ord (fun j _ p hp => ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩) (fun _ => rfl)
  -- Main term from sieve
  have hSieveMain : (1 / 20 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) - 1 / L ^ 10 ≤
      ∑ d ∈ Dset_cop, combWeight P1 P2 r R B d * gTot d :=
    sieve_main_term_lower hCM hLpos hlogL_ge2 (by linarith) rfl hw0_ge
      ((le_max_right _ _).trans hw35_big) ((le_max_left _ _).trans hw35_big) hsm_log hslack
      hMert hsm_bound (fun _ => rfl) hR_ge2 hzcut_R_ge rfl hP_disj hP_union
      (fun p hp => (mem_filter.mp hp).2) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => let h := hPall_info p (mem_filter.mp hp).1; ⟨h.1, h.2.1⟩)
      (fun p hp => let h := hPall_info p (mem_filter.mp hp).1; ⟨h.1, h.2.1⟩)
      hP2_eq_U (fun _ => rfl) hB_ord hsupport
  -- Lower bound on V(Pall)
  let D_N : ℝ := ∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q : ℝ) - 1) / ((q : ℝ) - 2)
  have hDN_ge1 : 1 ≤ D_N := singular_factor_ge_one N
  have hPodd_eq : P_odd =
      (Finset.range (⌊z⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ (p : ℝ) < z) := by
    have hflz : ⌊z⌋₊ = z0 + 1 := by
      have : z = ((z0 + 1 : ℕ) : ℝ) := by dsimp [z]; push_cast; rfl
      rw [this, Nat.floor_natCast]
    ext p
    simp only [P_odd, mem_filter, mem_range, hflz]
    constructor
    · rintro ⟨hlt, hpr, hp2⟩
      exact ⟨by omega, hpr, hp2, by dsimp [z]; exact_mod_cast hlt⟩
    · rintro ⟨_, hpr, hp2, hltR⟩
      have hlt : p < z0 + 1 := by
        have : (p : ℝ) < ((z0 + 1 : ℕ) : ℝ) := by simpa [z] using hltR
        exact Nat.cast_lt.mp this
      exact ⟨hlt, hpr, hp2⟩
  have hMert_prod : cM / L ≤ ∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [hPodd_eq]
    have h1 := hProd1d z hz_ge_zM
    have h2 : cM / L ≤ cM / Real.log z :=
      div_le_div_of_nonneg_left hcM.le (Real.log_pos (by linarith)) hlogz_le_L
    exact h2.trans h1
  have hV_lower_DN : (cM / L) * twinConst * (D_N / 512) ≤ ∏ p ∈ Pall, (1 - gTot p) := by
    have h1 := V_Pall_lower (show 1 ≤ N by omega)
    dsimp only at h1
    have h2 : (cM / L) * twinConst * (D_N / 512) ≤
        (∏ p ∈ P_odd, (1 - (1 : ℝ) / (p : ℝ))) * twinConst * (D_N / 512) := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hMert_prod htC_pos.le) (by linarith)
    exact h2.trans h1
  have hV_lower_base : c_main / L ≤ ∏ p ∈ Pall, (1 - gTot p) := by
    have h1 : c_main / L ≤ (cM / L) * twinConst * (D_N / 512) := by
      have heq : c_main / L = (cM / L) * twinConst * (1 / 512) := by dsimp [c_main]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    exact h1.trans hV_lower_DN
  -- Absorb Bonferroni error 1 / L^10
  have hBonf_abs : 1 / L ^ 10 ≤ (1 / 40 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) := by
    have h1 : 1 / L ^ 10 ≤ (1 / 40 : ℝ) * (c_main / L) := by
      have hL9 : 40 / c_main ≤ L ^ 9 :=
        (show 40 / c_main ≤ L by linarith).trans (le_self_pow₀ (by linarith) (by decide))
      rw [show (1 / 40 : ℝ) * (c_main / L) = c_main / (40 * L) by ring,
        div_le_div_iff₀ (pow_pos hLpos 10) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hL9 hc_main.le
      have hsimp : c_main * (40 / c_main) = 40 := by field_simp [hc_main.ne']
      rw [hsimp] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hLpos.le
      have hpow10 : L ^ 9 * L = L ^ 10 := by rw [← pow_succ]
      linarith only [hmul2, hpow10]
    exact h1.trans (mul_le_mul_of_nonneg_left hV_lower_base (by norm_num))
  have hMain_40 : (1 / 40 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) ≤
      ∑ d ∈ Dset_cop, combWeight P1 P2 r R B d * gTot d := by
    linarith only [hSieveMain, hBonf_abs]
  -- Apply arithmetic bridge
  have hSieve_cond : ∀ m : ℕ, 0 < m →
      (∑ d ∈ Dset_cop.filter (fun d => d ∣ m), combWeight P1 P2 r R B d) ≤
        if m.primeFactors ∩ Pall = ∅ then 1 else 0 := by
    intro m hm
    have h := sum_combWeight_divisors hP_disj
      (fun p hp => (hPall_info p (mem_filter.mp hp).1).1)
      (fun p hp => (hPall_info p (mem_filter.mp hp).1).1)
      hP2_eq_U hB_ord hsupport hm
    rwa [hP_union] at h
  have hBridge_lo := sifted_sum_ge_sieve_main_sub_err (by omega : 2 ≤ N) hz0_le_H'
    (min_le_right _ _) Pall (combWeight P1 P2 r R B)
    (fun d _ => abs_combWeight_le_one P1 P2 r R B d) hSieve_cond
  have hBridge_hi := sifted_sum_le_card_mul_log_add_gap (by omega : 100 ≤ N) hEven hHN
    (by omega : 3 ≤ z0)
  have hPall_eq : (Finset.range (z0 + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N) = Pall := by
    ext p; simp only [Pall, P_odd, mem_filter]; tauto
  dsimp only at hBridge_lo hBridge_hi
  rw [hPall_eq] at hBridge_hi
  have hErr_tot := rough_zero_error_sum (by omega : 1 ≤ N) rfl hLpos hL100 hM_BV hc_main
    hL_c2 hL6 hH'_ge_816 hH'_ge_4 hH'_ge_xBV hH'_le_N hx_BV
    (∏ p ∈ Pall, (1 - gTot p)) hV_lower_base
  dsimp only at hErr_tot
  -- Final chain
  have hMain_H' : (1 / 40 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) * (H' : ℝ) ≤
      (H' : ℝ) * (∑ d ∈ Dset_cop, combWeight P1 P2 r R B d * gTot d) := by
    have := mul_le_mul_of_nonneg_left hMain_40 hH'_pos.le
    linarith only [this]
  let target : Finset ℕ :=
    (Finset.Icc 0 (0 + H)).filter (fun p => Nat.Prime p ∧ 2 ≤ N - p ∧
      ∀ q ∈ (N - p).primeFactors, N < q ^ 10)
  have hBridge_lo' :
      (H' : ℝ) * (∑ d ∈ Dset_cop, combWeight P1 P2 r R B d * gTot d) -
        (∑ d ∈ Finset.Icc 1 D_lim, (endpointError (H' : ℝ) d : ℝ)) -
        (D_lim : ℝ) * ((z0 : ℝ) * L) ≤
      ∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
        ArithmeticFunction.vonMangoldt n := hBridge_lo
  have hBridge_hi' :
      (∑ n ∈ (Finset.Ioc z0 H').filter (fun n => (N - n).primeFactors ∩ Pall = ∅),
          ArithmeticFunction.vonMangoldt n) ≤
      (target.card : ℝ) * L + (Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ)) := hBridge_hi
  have hErr_tot' :
      (∑ d ∈ Finset.Icc 1 D_lim, (endpointError (H' : ℝ) d : ℝ)) +
        (D_lim : ℝ) * ((z0 : ℝ) * L) +
        (Chebyshev.psi (H' : ℝ) - Chebyshev.theta (H' : ℝ)) ≤
      (1 / 80 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) * (H' : ℝ) := hErr_tot
  have hCard_mul_L : (1 / 80 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) * (H' : ℝ) ≤
      (target.card : ℝ) * L := by
    linarith only [hBridge_lo', hBridge_hi', hErr_tot', hMain_H']
  have hLower_all : (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) / L ≤
      (1 / 80 : ℝ) * (∏ p ∈ Pall, (1 - gTot p)) * (H' : ℝ) := by
    have h1 := mul_le_mul hV_lower_DN hH'_half (by positivity)
      (Finset.prod_nonneg fun p hp => by
        linarith [(gTot_prime_bounds (hPall_info p hp).1 (hPall_info p hp).2.1).2.1])
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 80)
    have heq : (1 / 80 : ℝ) * ((cM / L) * twinConst * (D_N / 512) * ((1 / 2 : ℝ) * (H : ℝ))) =
        (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) / L := by ring
    linarith only [h2, heq]
  have hFinal_mul : (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) / L ≤ (target.card : ℝ) * L :=
    hLower_all.trans hCard_mul_L
  change (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) / L ^ 2 ≤ (target.card : ℝ)
  rw [div_le_iff₀ (pow_pos hLpos 2)]
  have hmul := mul_le_mul_of_nonneg_right hFinal_mul hLpos.le
  have hcancel : (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) / L * L =
      (cM / 81920 : ℝ) * twinConst * D_N * (H : ℝ) :=
    div_mul_cancel₀ _ hLpos.ne'
  rw [hcancel] at hmul
  have hsq : (target.card : ℝ) * L * L = (target.card : ℝ) * L ^ 2 := by ring
  linarith only [hmul, hsq]

end Assembly

end Task79bc3e40Work

theorem Conjectures.Cuts.Task79bc3e403f3927a1eb59a9e1 :
  have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   x5 = (0 : ℕ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ) := by
  dsimp only
  obtain ⟨x2, hx2_pos, x3, hx3⟩ := Task79bc3e40Work.main_rough_zero_theorem
  refine ⟨x2, hx2_pos, x3, fun x4 x5 x6 hx4 hEven _ hx56 hH hx5 => ?_⟩
  subst hx5
  exact hx3 x4 x6 hx4 hEven (by omega) hH
