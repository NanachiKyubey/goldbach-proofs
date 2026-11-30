import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

namespace CentralArcLowerBound

open Finset MeasureTheory
open scoped BigOperators

private lemma riemannZeta_ne_zero_of_grh
    (hGRH : ∀ (x1 : ℕ) [NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
      (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
      DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) :
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ (1 : ℂ) → riemannZeta s ≠ (0 : ℂ) := by
  intro s hs hne
  have hL := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
  rwa [DirichletCharacter.LFunction_modOne_eq] at hL

private lemma log_sq_le_64_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 64 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  set r1 := Real.sqrt x
  set r2 := Real.sqrt r1
  set r3 := Real.sqrt r2
  have hr1 : 0 < r1 := Real.sqrt_pos.mpr hx0
  have hr2 : 0 < r2 := Real.sqrt_pos.mpr hr1
  have hr3 : 0 < r3 := Real.sqrt_pos.mpr hr2
  have hpow : r3 ^ 8 = x := by
    have h1 : r3 ^ 2 = r2 := Real.sq_sqrt hr2.le
    have h2 : r2 ^ 2 = r1 := Real.sq_sqrt hr1.le
    have h3 : r1 ^ 2 = x := Real.sq_sqrt hx0.le
    calc
      r3 ^ 8 = ((r3 ^ 2) ^ 2) ^ 2 := by ring
      _ = (r2 ^ 2) ^ 2 := by rw [h1]
      _ = r1 ^ 2 := by rw [h2]
      _ = x := h3
  have hlog : Real.log x = 8 * Real.log r3 := by
    rw [← hpow, Real.log_pow]
    norm_num
  have hlog3 : Real.log r3 ≤ r3 := by
    linarith [Real.log_le_sub_one_of_pos hr3]
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le : Real.log x ≤ 8 * r3 := by linarith
  have hsq : Real.log x ^ 2 ≤ (8 * r3) ^ 2 := by nlinarith
  have hr3sq : r3 ^ 2 = r2 := Real.sq_sqrt hr2.le
  calc
    Real.log x ^ 2 ≤ 64 * r3 ^ 2 := by nlinarith
    _ = 64 * r2 := by rw [hr3sq]

private lemma psi_err_uniform
    (hRH : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ (1 : ℂ) → riemannZeta s ≠ (0 : ℂ))
    {N : ℕ} (hN : (10 : ℝ) ^ 22 ≤ (N : ℝ)) :
    ∀ k : ℕ, k ≤ N →
      |(∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) - (k : ℝ)| ≤
        (N : ℝ) / 100000 := by
  intro k hk
  by_cases hk74 : 74 ≤ k
  · have hk73 : (73.2 : ℝ) ≤ (k : ℝ) := by
      have : (74 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk74
      linarith
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH (k : ℝ) hk73
    have hfl : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
    rw [hfl] at hsch
    have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hkN
    have hlog_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith) hkN
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
    have hlogsq : Real.log (k : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 2 := by nlinarith
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have hnum_le : Real.sqrt (k : ℝ) * Real.log (k : ℝ) ^ 2 ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 :=
      mul_le_mul hsqrt_le hlogsq (sq_nonneg _) (Real.sqrt_nonneg _)
    have hdiv_le : Real.sqrt (k : ℝ) * Real.log (k : ℝ) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / 24 := by
      calc
        Real.sqrt (k : ℝ) * Real.log (k : ℝ) ^ 2 / (8 * Real.pi)
            ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / (8 * Real.pi) :=
              div_le_div_of_nonneg_right hnum_le (by linarith)
        _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 2 / 24 :=
              div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
                (by norm_num) hpi
    have h64 := log_sq_le_64_sqrt_sqrt hN1
    set r1 := Real.sqrt (N : ℝ)
    set r2 := Real.sqrt r1
    have hr1_ge : (10 : ℝ) ^ 11 ≤ r1 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 11)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr2_ge : (3 : ℝ) * 10 ^ 5 ≤ r2 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 5)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr1_sq : r1 ^ 2 = (N : ℝ) := Real.sq_sqrt (by linarith)
    have hr2_sq : r2 ^ 2 = r1 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hr2_pos : 0 < r2 := by linarith
    have hfinal : r1 * (64 * r2) / 24 ≤ (N : ℝ) / 100000 := by
      have hprod : r1 * r2 * r2 = (N : ℝ) := by
        calc
          r1 * r2 * r2 = r1 * r2 ^ 2 := by ring
          _ = r1 * r1 := by rw [hr2_sq]
          _ = r1 ^ 2 := by ring
          _ = (N : ℝ) := hr1_sq
      have h1 : r1 * (64 * r2) * 100000 ≤ 24 * (r1 * r2 * r2) := by
        have hcoeff : (64 : ℝ) * 100000 ≤ 24 * r2 := by linarith
        have hpos : 0 ≤ r1 * r2 := mul_nonneg (Real.sqrt_nonneg _) hr2_pos.le
        nlinarith
      rw [hprod] at h1
      linarith
    calc
      |(∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) - (k : ℝ)|
          ≤ Real.sqrt (k : ℝ) * Real.log (k : ℝ) ^ 2 / (8 * Real.pi) := hsch
      _ ≤ r1 * Real.log (N : ℝ) ^ 2 / 24 := hdiv_le
      _ ≤ r1 * (64 * r2) / 24 := by
            apply div_le_div_of_nonneg_right
            exact mul_le_mul_of_nonneg_left h64 (Real.sqrt_nonneg _)
            norm_num
      _ ≤ (N : ℝ) / 100000 := hfinal
  · have hk_le : k ≤ 73 := by omega
    have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have hsum_le : ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n ≤ 73 * 73 := by
      calc
        ∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n
            ≤ ∑ n ∈ Finset.Icc 1 k, (73 : ℝ) := by
              apply Finset.sum_le_sum
              intro n hn
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hnk : n ≤ 73 := (Finset.mem_Icc.mp hn).2.trans hk_le
              have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
                ArithmeticFunction.vonMangoldt_le_log
              have hlog : Real.log (n : ℝ) ≤ (n : ℝ) := by
                linarith [Real.log_le_sub_one_of_pos hnpos]
              have hnR : (n : ℝ) ≤ 73 := by exact_mod_cast hnk
              linarith
        _ = ((Finset.Icc 1 k).card : ℝ) * 73 := by simp
        _ ≤ 73 * 73 := by
              have hcard : (Finset.Icc 1 k).card ≤ 73 := by simp; omega
              have hcardR : ((Finset.Icc 1 k).card : ℝ) ≤ 73 := by exact_mod_cast hcard
              linarith
    have hkR : (k : ℝ) ≤ 73 := by exact_mod_cast hk_le
    rw [abs_le]
    constructor <;> linarith

private lemma abel_sum_sub_integral
    (c : ℕ → ℝ) (F F' : ℝ → ℂ) (N : ℕ)
    (hFN : F (N : ℝ) = 0)
    (hF : ∀ t : ℝ, HasDerivAt F (F' t) t)
    (hF' : Continuous F') :
    let A : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, c n
    (∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * F (n : ℝ)) - (∫ t in (0 : ℝ)..(N : ℝ), F t) =
      - ∑ k ∈ Finset.range N,
          ∫ t in (k : ℝ)..((k : ℝ) + 1), (((A k : ℝ) - t : ℝ) : ℂ) * F' t := by
  intro A
  have hFcont : Continuous F := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hA0 : A 0 = 0 := by simp [A]
  have hAstep : ∀ k : ℕ, A (k + 1) - A k = c (k + 1) := by
    intro k
    simp only [A]
    have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hset, Finset.sum_insert hnotmem]
    ring
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * F (n : ℝ)) =
        - ∑ k ∈ Finset.range N, (A k : ℂ) * (F ((k : ℝ) + 1) - F (k : ℝ)) := by
    have h1 :
        ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * F (n : ℝ) =
          ∑ k ∈ Finset.range N, ((A (k + 1) : ℂ) - (A k : ℂ)) * F ((k : ℝ) + 1) := by
      have hbi :
          ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * F (n : ℝ) =
            ∑ k ∈ Finset.range N, (c (k + 1) : ℂ) * F (((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [Finset.mem_range]
          omega
        · intro a ha b hb hab
          rw [Finset.mem_Icc] at ha hb
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          have hns : n - 1 + 1 = n := by omega
          rw [hns]
      rw [hbi]
      apply Finset.sum_congr rfl
      intro k _
      rw [← hAstep k]
      push_cast
      ring
    have htel :
        ∑ k ∈ Finset.range N,
          ((A (k + 1) : ℂ) * F (((k + 1 : ℕ) : ℝ)) - (A k : ℂ) * F (k : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun k => (A k : ℂ) * F (k : ℝ)) N]
      simp [hA0, hFN]
    have hcomb :
        (∑ k ∈ Finset.range N, ((A (k + 1) : ℂ) - (A k : ℂ)) * F ((k : ℝ) + 1)) +
          (∑ k ∈ Finset.range N, (A k : ℂ) * (F ((k : ℝ) + 1) - F (k : ℝ))) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert htel using 1
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [h1]
    exact eq_neg_of_add_eq_zero_left hcomb
  have hint_split :
      (∫ t in (0 : ℝ)..(N : ℝ), F t) =
        ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), F t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (μ := volume)
      (a := fun k : ℕ => (k : ℝ))
      (n := N)
      (fun k _ => hFcont.intervalIntegrable _ _)
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using h.symm
  have hibp : ∀ k : ℕ,
      (∫ t in (k : ℝ)..((k : ℝ) + 1), F t) +
        (∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) * F' t) =
        (((k + 1 : ℕ) : ℝ) : ℂ) * F (((k + 1 : ℕ) : ℝ)) - ((k : ℝ) : ℂ) * F (k : ℝ) := by
    intro k
    have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun x : ℝ => (x : ℂ) * F x) (F t + (t : ℂ) * F' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa [one_mul] using h1.fun_mul (hF t)
    have hint1 : IntervalIntegrable F volume (k : ℝ) ((k : ℝ) + 1) :=
      hFcont.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) * F' t) volume (k : ℝ) ((k : ℝ) + 1) :=
      (Complex.continuous_ofReal.mul hF').intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    convert hftc using 1
    push_cast
    ring
  have hint_eq :
      (∫ t in (0 : ℝ)..(N : ℝ), F t) =
        - ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) * F' t := by
    rw [hint_split]
    have htel :
        ∑ k ∈ Finset.range N,
          ((((k + 1 : ℕ) : ℝ) : ℂ) * F (((k + 1 : ℕ) : ℝ)) - ((k : ℝ) : ℂ) * F (k : ℝ)) = 0 := by
      rw [Finset.sum_range_sub (fun k => ((k : ℝ) : ℂ) * F (k : ℝ)) N]
      simp [hFN]
    have hcomb :
        (∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), F t) +
          (∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) * F' t) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert htel using 1
      apply Finset.sum_congr rfl
      intro k _
      exact hibp k
    exact eq_neg_of_add_eq_zero_left hcomb
  have hAk_int : ∀ k : ℕ,
      (A k : ℂ) * (F ((k : ℝ) + 1) - F (k : ℝ)) =
        ∫ t in (k : ℝ)..((k : ℝ) + 1), (A k : ℂ) * F' t := by
    intro k
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hF t) (hF'.intervalIntegrable (k : ℝ) ((k : ℝ) + 1))
    rw [← hftc, intervalIntegral.integral_const_mul]
  rw [hsum_eq, hint_eq]
  have hsub :
      (- ∑ k ∈ Finset.range N, (A k : ℂ) * (F ((k : ℝ) + 1) - F (k : ℝ))) -
        (- ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) * F' t) =
      - ∑ k ∈ Finset.range N,
          ((∫ t in (k : ℝ)..((k : ℝ) + 1), (A k : ℂ) * F' t) -
            (∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) * F' t)) := by
    simp_rw [hAk_int]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hintA : IntervalIntegrable (fun t : ℝ => (A k : ℂ) * F' t) volume (k : ℝ) ((k : ℝ) + 1) :=
    (continuous_const.mul hF').intervalIntegrable _ _
  have hintT : IntervalIntegrable (fun t : ℝ => (t : ℂ) * F' t) volume (k : ℝ) ((k : ℝ) + 1) :=
    (Complex.continuous_ofReal.mul hF').intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hintA hintT]
  apply intervalIntegral.integral_congr
  intro t _
  push_cast
  ring

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y := fun y hy => Real.sin_le hy
  have h2 : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := by
    intro y hy
    let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
      intro t
      have ha := Real.hasDerivAt_cos t
      have hb : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
        have hc : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hc
      convert ha.fun_sub hb using 1
      ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        linarith [h1 t ht.le]
    have hg0 : g 0 = 0 := by simp [g]
    have hge : g 0 ≤ g y := hmono (le_refl (0 : ℝ)) hy hy
    dsimp [g] at hge hg0
    linarith
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hfderiv : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have ha := Real.hasDerivAt_sin t
    have hb : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hc : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (t ^ 2 / 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (6 : ℝ) using 1
        ring
      exact (hasDerivAt_id t).fun_sub hc
    exact ha.fun_sub hb
  have hfmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hfderiv t).continuousAt).continuousOn
    · exact fun t _ => (hfderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hfderiv t).deriv]
      linarith [h2 t ht.le]
  have hf0 : f 0 = 0 := by simp [f]
  have hge : f 0 ≤ f x := hfmono (le_refl (0 : ℝ)) hx hx
  dsimp [f] at hge hf0
  linarith

private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := x) (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) x,
      ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa only [one_mul, sub_zero] using hle

private lemma main_integral_eval {N : ℕ} (hN : 0 < N) (α : ℝ) (hα : |α| ≤ 1 / (8 * (N : ℝ))) :
    let θ : ℝ := (N : ℝ) * α
    (∫ t in (0 : ℝ)..(N : ℝ),
      ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))) =
      (((N : ℝ) * (if θ = 0 then (1 / 2 : ℝ) else
        Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2))) : ℝ) : ℂ) := by
  intro θ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hθ_abs : |θ| ≤ 1 / 8 := by
    dsimp [θ]
    rw [abs_mul, abs_of_pos hNpos]
    have hmul := mul_le_mul_of_nonneg_left hα hNpos.le
    calc
      (N : ℝ) * |α| ≤ (N : ℝ) * (1 / (8 * (N : ℝ))) := hmul
      _ = 1 / 8 := by field_simp [hNne]
  have hθ1 : θ ≠ 1 := by
    intro h
    rw [h, abs_one] at hθ_abs
    norm_num at hθ_abs
  have hθm1 : θ ≠ -1 := by
    intro h
    rw [h, abs_neg, abs_one] at hθ_abs
    norm_num at hθ_abs
  have hexpand : ∀ t : ℝ,
      ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2))) =
      (1 / 2 : ℂ) * Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) -
      (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I) -
      (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I) := by
    intro t
    have hsin : (Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) =
        (1 - Real.cos (2 * Real.pi * t / (N : ℝ))) / 2 := by
      have hc := Real.cos_two_mul (Real.pi * t / (N : ℝ))
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * t / (N : ℝ))
      have h2 : 2 * (Real.pi * t / (N : ℝ)) = 2 * Real.pi * t / (N : ℝ) := by ring
      rw [h2] at hc
      linarith
    have hcosC : ((Real.cos (2 * Real.pi * t / (N : ℝ)) : ℝ) : ℂ) =
        (Complex.exp (↑(2 * Real.pi * t / (N : ℝ)) * Complex.I) +
         Complex.exp (↑(-(2 * Real.pi * t / (N : ℝ))) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg, neg_mul]
    rw [hsin]
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, hcosC]
    have hphase : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)) =
        ↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I := by
      push_cast
      ring
    rw [hphase]
    have he1 :
        Complex.exp (↑(2 * Real.pi * t / (N : ℝ)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hreal :
          2 * Real.pi * t / (N : ℝ) + 2 * Real.pi * α * (t - (N : ℝ) / 2) =
          2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi := by
        field_simp [hNne]
        ring
      rw [← add_mul, ← Complex.ofReal_add, hreal]
    have he2 :
        Complex.exp (↑(-(2 * Real.pi * t / (N : ℝ))) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hreal :
          -(2 * Real.pi * t / (N : ℝ)) + 2 * Real.pi * α * (t - (N : ℝ) / 2) =
          2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi := by
        field_simp [hNne]
        ring
      rw [← add_mul, ← Complex.ofReal_add, hreal]
    have hlin :
        ((1 : ℂ) - (Complex.exp (↑(2 * Real.pi * t / (N : ℝ)) * Complex.I) +
          Complex.exp (↑(-(2 * Real.pi * t / (N : ℝ))) * Complex.I)) / 2) / 2 *
          Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) =
        (1 / 2 : ℂ) * Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) -
        (1 / 4 : ℂ) * (Complex.exp (↑(2 * Real.pi * t / (N : ℝ)) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I)) -
        (1 / 4 : ℂ) * (Complex.exp (↑(-(2 * Real.pi * t / (N : ℝ))) * Complex.I) *
          Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I)) := by
      ring
    rw [hlin, he1, he2]
  have hint_exp : ∀ (ω c : ℝ), ω ≠ 0 →
      (∫ t in (0 : ℝ)..(N : ℝ), Complex.exp (↑(2 * Real.pi * ω * (t - (N : ℝ) / 2) + c) * Complex.I)) =
        Complex.exp (↑c * Complex.I) *
          (((Real.sin (Real.pi * ω * (N : ℝ)) / (Real.pi * ω) : ℝ) : ℂ)) := by
    intro ω c hω
    let a : ℂ := ↑(2 * Real.pi * ω) * Complex.I
    have ha0 : a ≠ 0 := by
      dsimp [a]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω)) Complex.I_ne_zero
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun u : ℝ => Complex.exp (↑(2 * Real.pi * ω * (u - (N : ℝ) / 2) + c) * Complex.I) / a)
          (Complex.exp (↑(2 * Real.pi * ω * (t - (N : ℝ) / 2) + c) * Complex.I)) t := by
      intro t
      have hlin : HasDerivAt (fun u : ℝ => ↑(2 * Real.pi * ω * (u - (N : ℝ) / 2) + c) * Complex.I) a t := by
        have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * ω * (u - (N : ℝ) / 2) + c) (2 * Real.pi * ω) t := by
          simpa using (((hasDerivAt_id t).sub_const ((N : ℝ) / 2)).const_mul (2 * Real.pi * ω)).add_const c
        exact h1.ofReal_comp.mul_const Complex.I
      have hcexp := hlin.cexp
      convert hcexp.div_const a using 1
      rw [mul_div_cancel_right₀ _ ha0]
    have hcont : Continuous (fun t : ℝ => Complex.exp (↑(2 * Real.pi * ω * (t - (N : ℝ) / 2) + c) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const)).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
    have htop : (2 * Real.pi * ω * ((N : ℝ) - (N : ℝ) / 2) + c : ℝ) = c + Real.pi * ω * (N : ℝ) := by ring
    have hbot : (2 * Real.pi * ω * ((0 : ℝ) - (N : ℝ) / 2) + c : ℝ) = c + -(Real.pi * ω * (N : ℝ)) := by ring
    rw [htop, hbot]
    have h1 : Complex.exp (↑(c + Real.pi * ω * (N : ℝ)) * Complex.I) =
        Complex.exp (↑c * Complex.I) * Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (↑(c + -(Real.pi * ω * (N : ℝ))) * Complex.I) =
        Complex.exp (↑c * Complex.I) * Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
    have hsinC : Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I) -
        Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I)) =
        2 * Complex.I * ((Real.sin (Real.pi * ω * (N : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin, neg_mul]
      have hsq : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hring :
          2 * Complex.I * ((Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I)) -
            Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I)) * Complex.I / 2) =
          (Complex.I * Complex.I) * (Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I)) -
            Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I)) := by
        ring
      rw [hring, hsq]
      ring
    have hpiω : (Real.pi * ω : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hω
    have hpiωC : ((Real.pi * ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpiω
    calc
      Complex.exp (↑c * Complex.I) * Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I) / a -
          Complex.exp (↑c * Complex.I) * Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I)) / a
          = Complex.exp (↑c * Complex.I) *
              (Complex.exp (↑(Real.pi * ω * (N : ℝ)) * Complex.I) -
                Complex.exp (-(↑(Real.pi * ω * (N : ℝ)) * Complex.I))) / a := by ring
      _ = Complex.exp (↑c * Complex.I) *
            (2 * Complex.I * ((Real.sin (Real.pi * ω * (N : ℝ)) : ℝ) : ℂ)) / a := by rw [hsinC]
      _ = Complex.exp (↑c * Complex.I) *
            (((Real.sin (Real.pi * ω * (N : ℝ)) / (Real.pi * ω) : ℝ) : ℂ)) := by
            dsimp [a]
            push_cast
            field_simp [ha0, hpiωC, Complex.I_ne_zero]
  have hce1 : Complex.exp (↑Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hce2 : Complex.exp (↑(-Real.pi) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hωp : α + 1 / (N : ℝ) ≠ 0 := by
    intro h
    have : θ = -1 := by
      dsimp [θ]
      have h1 : α = -(1 / (N : ℝ)) := eq_neg_of_add_eq_zero_left h
      rw [h1]; field_simp [hNne]
    exact hθm1 this
  have hωm : α - 1 / (N : ℝ) ≠ 0 := by
    intro h
    have : θ = 1 := by
      dsimp [θ]
      have h1 : α = 1 / (N : ℝ) := sub_eq_zero.mp h
      rw [h1]; field_simp [hNne]
    exact hθ1 this
  have hI1 : IntervalIntegrable
      (fun t : ℝ => (1 / 2 : ℂ) * Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I))
      volume 0 (N : ℝ) := by
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hI2 : IntervalIntegrable
      (fun t : ℝ => (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I))
      volume 0 (N : ℝ) := by
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hI3 : IntervalIntegrable
      (fun t : ℝ => (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I))
      volume 0 (N : ℝ) := by
    exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hrw :
      (∫ t in (0 : ℝ)..(N : ℝ),
        ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))) =
      (1 / 2 : ℂ) * (∫ t in (0 : ℝ)..(N : ℝ), Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I)) -
      (1 / 4 : ℂ) * (∫ t in (0 : ℝ)..(N : ℝ), Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I)) -
      (1 / 4 : ℂ) * (∫ t in (0 : ℝ)..(N : ℝ), Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I)) := by
    calc
      _ = ∫ t in (0 : ℝ)..(N : ℝ),
            ((1 / 2 : ℂ) * Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I) -
             (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I) -
             (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I)) := by
            apply intervalIntegral.integral_congr
            intro t _
            exact hexpand t
      _ = (∫ t in (0 : ℝ)..(N : ℝ), (1 / 2 : ℂ) * Complex.exp (↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I)) -
          (∫ t in (0 : ℝ)..(N : ℝ), (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α + 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + Real.pi) * Complex.I)) -
          (∫ t in (0 : ℝ)..(N : ℝ), (1 / 4 : ℂ) * Complex.exp (↑(2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi) * Complex.I)) := by
            rw [intervalIntegral.integral_sub (hI1.sub hI2) hI3,
              intervalIntegral.integral_sub hI1 hI2]
      _ = _ := by
            simp only [intervalIntegral.integral_const_mul]
  rw [hrw]
  have hp_arg : Real.pi * (α + 1 / (N : ℝ)) * (N : ℝ) = Real.pi * θ + Real.pi := by
    dsimp [θ]; field_simp [hNne]
  have hm_arg : Real.pi * (α - 1 / (N : ℝ)) * (N : ℝ) = Real.pi * θ - Real.pi := by
    dsimp [θ]; field_simp [hNne]
  have hsin_p : Real.sin (Real.pi * (α + 1 / (N : ℝ)) * (N : ℝ)) = -Real.sin (Real.pi * θ) := by
    rw [hp_arg, Real.sin_add_pi]
  have hsin_m : Real.sin (Real.pi * (α - 1 / (N : ℝ)) * (N : ℝ)) = -Real.sin (Real.pi * θ) := by
    rw [hm_arg, Real.sin_sub_pi]
  have hint_p := hint_exp (α + 1 / (N : ℝ)) Real.pi hωp
  have hint_m := hint_exp (α - 1 / (N : ℝ)) (-Real.pi) hωm
  rw [hce1, hsin_p] at hint_p
  rw [hce2, hsin_m] at hint_m
  have hsub_eq : ∀ t : ℝ,
      2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) - Real.pi =
      2 * Real.pi * (α - 1 / (N : ℝ)) * (t - (N : ℝ) / 2) + -Real.pi := fun _ => sub_eq_add_neg _ _
  simp_rw [hsub_eq]
  rw [hint_p, hint_m]
  by_cases hθ0 : θ = 0
  · simp only [hθ0, ↓reduceIte, mul_zero, Real.sin_zero, neg_zero, zero_div, Complex.ofReal_zero,
      mul_zero, sub_zero]
    have hα0 : α = 0 := by
      dsimp [θ] at hθ0
      exact (mul_eq_zero.mp hθ0).resolve_left hNne
    simp [hα0]
    ring
  · simp only [hθ0, ↓reduceIte]
    have hα0 : α ≠ 0 := by
      intro h; apply hθ0; simp [θ, h]
    have hint_0 := hint_exp α 0 hα0
    simp only [add_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hint_0
    rw [hint_0]
    have hαN : Real.pi * α * (N : ℝ) = Real.pi * θ := by dsimp [θ]; ring
    rw [hαN]
    have h1mθ2 : (1 - θ ^ 2 : ℝ) ≠ 0 := by
      intro h
      have hsq : θ ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · exact hθ1 h1
      · exact hθm1 h2
    have hreal_id :
        (1 / 2 : ℝ) * (Real.sin (Real.pi * θ) / (Real.pi * α)) -
        (1 / 4 : ℝ) * ((-1 : ℝ) * (-Real.sin (Real.pi * θ) / (Real.pi * (α + 1 / (N : ℝ))))) -
        (1 / 4 : ℝ) * ((-1 : ℝ) * (-Real.sin (Real.pi * θ) / (Real.pi * (α - 1 / (N : ℝ))))) =
        (N : ℝ) * (Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2))) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hαp : α + 1 / (N : ℝ) ≠ 0 := hωp
      have hαm : α - 1 / (N : ℝ) ≠ 0 := hωm
      have hθ_eq : α = θ / (N : ℝ) := by dsimp [θ]; field_simp [hNne]
      have hθp : θ + 1 ≠ 0 := by intro h; exact hθm1 (by linarith)
      have hθm : θ - 1 ≠ 0 := by intro h; exact hθ1 (by linarith)
      rw [hθ_eq]
      field_simp [hNne, hpi, hθ0, hθp, hθm, h1mθ2]
      ring
    convert congrArg Complex.ofReal hreal_id using 1
    push_cast
    ring

private lemma M_bounds {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    let M : ℝ := if θ = 0 then 1 / 2 else Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2))
    (0.4945 : ℝ) ≤ M ∧ M ≤ (0.508 : ℝ) := by
  intro M
  by_cases h0 : θ = 0
  · simp only [M, h0, ↓reduceIte]
    norm_num
  · simp only [M, h0, ↓reduceIte]
    have hθsq : θ ^ 2 ≤ 1 / 64 := by
      have h := sq_le_sq.mpr (show |θ| ≤ |1 / 8| by simpa using hθ)
      linarith
    have hden_pos : 0 < 1 - θ ^ 2 := by linarith
    have habs_pos : 0 < |θ| := abs_pos.mpr h0
    have hratio : Real.sin (Real.pi * θ) / (Real.pi * θ) =
        Real.sin (Real.pi * |θ|) / (Real.pi * |θ|) := by
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · rw [abs_of_neg hlt]
        have : Real.pi * -θ = -(Real.pi * θ) := by ring
        rw [this, Real.sin_neg]
        ring
      · rw [abs_of_pos hgt]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hx_nonneg : 0 ≤ Real.pi * |θ| := by positivity
    have hx_pos : 0 < Real.pi * |θ| := by positivity
    have hsin_ge := sin_ge_sub_cube_div_six hx_nonneg
    have hsin_le := Real.sin_le hx_nonneg
    have hq_ge : 1 - (Real.pi * |θ|) ^ 2 / 6 ≤ Real.sin (Real.pi * |θ|) / (Real.pi * |θ|) := by
      rw [le_div_iff₀ hx_pos]
      nlinarith
    have hq_le : Real.sin (Real.pi * |θ|) / (Real.pi * |θ|) ≤ 1 := by
      rw [div_le_iff₀ hx_pos]
      linarith
    have hrew : Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2)) =
        (Real.sin (Real.pi * θ) / (Real.pi * θ)) / (2 * (1 - θ ^ 2)) := by
      field_simp [hpi_pos.ne', h0, hden_pos.ne']
    rw [hrew, hratio]
    have hpisq : Real.pi ^ 2 < 9.93 := by nlinarith
    have habssq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    constructor
    · rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - θ ^ 2))]
      have h1 : (Real.pi * |θ|) ^ 2 = Real.pi ^ 2 * θ ^ 2 := by rw [mul_pow, habssq]
      nlinarith
    · rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - θ ^ 2))]
      linarith

private lemma weights_sum_eq {L : ℕ} (hL : 4 ≤ L) :
    let wf : ℕ → ℝ := fun k =>
      if k = 1 ∨ k = L then 1 / 3 else if k = 2 ∨ k + 1 = L then 2 / 3 else 1
    (∑ i : Fin L, wf ((i : ℕ) + 1)) = ((L - 2 : ℕ) : ℝ) := by
  intro wf
  have hrew : (∑ i : Fin L, wf ((i : ℕ) + 1)) = ∑ k ∈ Finset.Icc 1 L, wf k := by
    refine Finset.sum_bij (fun i _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_Icc]
      exact ⟨by omega, i.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _; rfl
  rw [hrew]
  have hdiff : ∀ k ∈ Finset.Icc 1 L,
      wf k = 1 - (if k = 1 then 2 / 3 else 0) - (if k = L then 2 / 3 else 0) -
        (if k = 2 then 1 / 3 else 0) - (if k = L - 1 then 1 / 3 else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    dsimp [wf]
    by_cases h1 : k = 1
    · rw [h1]
      have hneL : 1 ≠ L := by omega
      have hneLm1 : 1 ≠ L - 1 := by omega
      simp [hneL, hneLm1]
      norm_num
    · by_cases hL1 : k = L
      · rw [hL1]
        have hne1 : L ≠ 1 := by omega
        have hne2 : L ≠ 2 := by omega
        have hneLm1 : L ≠ L - 1 := by omega
        simp [hne1, hne2, hneLm1]
        norm_num
      · by_cases h2 : k = 2
        · rw [h2]
          have hne1 : (2 : ℕ) ≠ 1 := by omega
          have hneL : (2 : ℕ) ≠ L := by omega
          have hneLm1 : (2 : ℕ) ≠ L - 1 := by omega
          simp [hne1, hneL, hneLm1]
          norm_num
        · by_cases hLm1 : k = L - 1
          · rw [hLm1]
            have h1' : L - 1 ≠ 1 := by omega
            have h2' : L - 1 ≠ 2 := by omega
            have hL' : L - 1 ≠ L := by omega
            have hs : L - 1 + 1 = L := by omega
            simp [h1', h2', hL', hs]
            norm_num
          · have hkp1 : k + 1 ≠ L := by omega
            simp [h1, hL1, h2, hLm1, hkp1]
  rw [Finset.sum_congr rfl hdiff]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_Icc]
  have h1m : 1 ≤ 1 ∧ 1 ≤ L := ⟨le_rfl, by omega⟩
  have hLm : 1 ≤ L ∧ L ≤ L := ⟨by omega, le_rfl⟩
  have h2m : 1 ≤ 2 ∧ 2 ≤ L := ⟨by omega, by omega⟩
  have hLm1m : 1 ≤ L - 1 ∧ L - 1 ≤ L := ⟨by omega, by omega⟩
  simp only [h1m, hLm, h2m, hLm1m, and_self, ↓reduceIte, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hsub : (L + 1 - 1 : ℕ) = L := by omega
  rw [hsub]
  have hcast : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ L)]
    norm_num
  rw [hcast]
  ring

private lemma geom_two_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, (2 : ℝ) ^ (k + 1)) = 2 * ((2 : ℝ) ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma weights_two_pow_sum_le {L : ℕ} (hL : 4 ≤ L) :
    let wf : ℕ → ℝ := fun k =>
      if k = 1 ∨ k = L then 1 / 3 else if k = 2 ∨ k + 1 = L then 2 / 3 else 1
    (∑ i : Fin L, wf ((i : ℕ) + 1) * ((2 : ℕ) ^ ((i : ℕ) + 1) : ℝ)) ≤
      (7 / 6 : ℝ) * (2 : ℝ) ^ L := by
  intro wf
  have hrew : (∑ i : Fin L, wf ((i : ℕ) + 1) * ((2 : ℕ) ^ ((i : ℕ) + 1) : ℝ)) =
      ∑ k ∈ Finset.range L, wf (k + 1) * (2 : ℝ) ^ (k + 1) := by
    have hcast : (∑ i : Fin L, wf ((i : ℕ) + 1) * ((2 : ℕ) ^ ((i : ℕ) + 1) : ℝ)) =
        ∑ i : Fin L, wf ((i : ℕ) + 1) * (2 : ℝ) ^ ((i : ℕ) + 1) := by
      apply Finset.sum_congr rfl; intro i _; push_cast; rfl
    rw [hcast, Fin.sum_univ_eq_sum_range (fun k => wf (k + 1) * (2 : ℝ) ^ (k + 1))]
  rw [hrew]
  have hsplit : L = (L - 2) + 2 := by omega
  have hsum :
      ∑ k ∈ Finset.range L, wf (k + 1) * (2 : ℝ) ^ (k + 1) =
        (∑ k ∈ Finset.range (L - 2), wf (k + 1) * (2 : ℝ) ^ (k + 1)) +
        wf (L - 1) * (2 : ℝ) ^ (L - 1) +
        wf L * (2 : ℝ) ^ L := by
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : L - 2 + 1 = L - 1 := by omega
    have h2 : L - 1 + 1 = L := by omega
    rw [h1, h2]
  rw [hsum]
  have hwf_le : ∀ k : ℕ, wf k ≤ 1 := by
    intro k
    dsimp [wf]
    split_ifs <;> norm_num
  have hfirst :
      (∑ k ∈ Finset.range (L - 2), wf (k + 1) * (2 : ℝ) ^ (k + 1)) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ L := by
    calc
      (∑ k ∈ Finset.range (L - 2), wf (k + 1) * (2 : ℝ) ^ (k + 1))
          ≤ ∑ k ∈ Finset.range (L - 2), (2 : ℝ) ^ (k + 1) := by
            apply Finset.sum_le_sum
            intro k _
            have hle := hwf_le (k + 1)
            have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
            nlinarith
      _ = 2 * ((2 : ℝ) ^ (L - 2) - 1) := geom_two_sum (L - 2)
      _ ≤ 2 * (2 : ℝ) ^ (L - 2) := by linarith
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ L := by
            have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 2) * 4 := by
              conv_lhs => rw [hsplit]
              rw [pow_add]
              norm_num
            rw [hpow]
            ring
  have hwfL : wf L = 1 / 3 := by
    dsimp [wf]
    simp
  have hwfLm1 : wf (L - 1) = 2 / 3 := by
    dsimp [wf]
    have h1 : L - 1 ≠ 1 := by omega
    have h2 : L - 1 ≠ L := by omega
    have h3 : L - 1 + 1 = L := by omega
    simp [h1, h2, h3]
  have hpowLm1 : (2 : ℝ) ^ (L - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ L := by
    have hL1 : L = (L - 1) + 1 := by omega
    conv_rhs => rw [hL1, pow_succ]
    ring
  rw [hwfL, hwfLm1, hpowLm1]
  linarith

private lemma norm_pow_sub_one_le {u : ℂ} {r : ℝ} (hr : 0 ≤ r) (hu : ‖u - 1‖ ≤ r) :
    ∀ m : ℕ, ‖u ^ m - 1‖ ≤ (1 + r) ^ m - 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hu_norm : ‖u‖ ≤ 1 + r := by
      have h := norm_add_le (u - 1) 1
      simp only [sub_add_cancel, norm_one] at h
      linarith
    have hid : u ^ (m + 1) - 1 = u * (u ^ m - 1) + (u - 1) := by ring
    rw [hid]
    have h1 : ‖u * (u ^ m - 1) + (u - 1)‖ ≤ ‖u‖ * ‖u ^ m - 1‖ + ‖u - 1‖ := by
      calc
        ‖u * (u ^ m - 1) + (u - 1)‖ ≤ ‖u * (u ^ m - 1)‖ + ‖u - 1‖ := norm_add_le _ _
        _ = ‖u‖ * ‖u ^ m - 1‖ + ‖u - 1‖ := by rw [norm_mul]
    have h2 : ‖u‖ * ‖u ^ m - 1‖ ≤ (1 + r) * ((1 + r) ^ m - 1) :=
      mul_le_mul hu_norm ih (norm_nonneg _) (by linarith)
    calc
      ‖u * (u ^ m - 1) + (u - 1)‖ ≤ (1 + r) * ((1 + r) ^ m - 1) + r := by linarith
      _ = (1 + r) ^ (m + 1) - 1 := by ring

private lemma norm_prod_pow_sub_one_le {z w : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : ‖z - 1‖ ≤ r) (hw : ‖w - 1‖ ≤ r) (a b : ℕ) :
    ‖z ^ a * w ^ b - 1‖ ≤ (1 + r) ^ (a + b) - 1 := by
  have hza := norm_pow_sub_one_le hr hz a
  have hwb := norm_pow_sub_one_le hr hw b
  have hz_norm : ‖z ^ a‖ ≤ (1 + r) ^ a := by
    have h := norm_add_le (z ^ a - 1) 1
    simp only [sub_add_cancel, norm_one] at h
    linarith
  have hid : z ^ a * w ^ b - 1 = z ^ a * (w ^ b - 1) + (z ^ a - 1) := by ring
  rw [hid]
  calc
    ‖z ^ a * (w ^ b - 1) + (z ^ a - 1)‖
        ≤ ‖z ^ a * (w ^ b - 1)‖ + ‖z ^ a - 1‖ := norm_add_le _ _
    _ = ‖z ^ a‖ * ‖w ^ b - 1‖ + ‖z ^ a - 1‖ := by rw [norm_mul]
    _ ≤ (1 + r) ^ a * ((1 + r) ^ b - 1) + ((1 + r) ^ a - 1) := by
          have h1 := mul_le_mul hz_norm hwb (norm_nonneg _) (by positivity)
          linarith
    _ = (1 + r) ^ (a + b) - 1 := by rw [pow_add]; ring

private lemma shifted_S_approx
    (hRH : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ (1 : ℂ) → riemannZeta s ≠ (0 : ℂ))
    {N : ℕ} (hN : (10 : ℝ) ^ 22 ≤ (N : ℝ)) (α : ℝ) (hα : |α| ≤ 1 / (8 * (N : ℝ))) :
    let e : ℝ → ℂ := fun y => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑y)
    let S : ℂ := ∑ n ∈ Finset.Icc 1 N,
      ↑(ArithmeticFunction.vonMangoldt n * Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2) *
        e ((n : ℝ) * α)
    let θ : ℝ := (N : ℝ) * α
    let M : ℝ := if θ = 0 then 1 / 2 else Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2))
    ‖S * e (-(N : ℝ) * α / 2) - (((N : ℝ) * M : ℝ) : ℂ)‖ ≤ (N : ℝ) / 10000 := by
  intro e S θ M
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNnat : 0 < N := by exact_mod_cast hNpos
  let F : ℝ → ℂ := fun t =>
    ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))
  let F' : ℝ → ℂ := fun t =>
    (((2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
        Real.cos (Real.pi * t / (N : ℝ)) : ℝ) : ℂ) +
      ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ((2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ))) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))
  have hFN : F (N : ℝ) = 0 := by
    dsimp [F]
    have harg : Real.pi * (N : ℝ) / (N : ℝ) = Real.pi := by field_simp [hNne]
    rw [harg, Real.sin_pi]
    simp
  have hFderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.pi * u / (N : ℝ)) (Real.pi / (N : ℝ)) t := by
      have := ((hasDerivAt_id t).const_mul Real.pi).div_const (N : ℝ)
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * u / (N : ℝ)))
        (Real.cos (Real.pi * t / (N : ℝ)) * (Real.pi / (N : ℝ))) t :=
      (Real.hasDerivAt_sin _).comp t h1
    have h3 : HasDerivAt (fun u : ℝ => Real.sin (Real.pi * u / (N : ℝ)) ^ 2)
        (2 * Real.sin (Real.pi * t / (N : ℝ)) *
          (Real.cos (Real.pi * t / (N : ℝ)) * (Real.pi / (N : ℝ)))) t := by
      simpa using h2.fun_pow 2
    have h3C : HasDerivAt (fun u : ℝ => ((Real.sin (Real.pi * u / (N : ℝ)) ^ 2 : ℝ) : ℂ))
        ((2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
          Real.cos (Real.pi * t / (N : ℝ)) : ℝ) : ℂ) t := by
      convert h3.ofReal_comp using 1
      congr 1
      ring
    have hlin : HasDerivAt (fun u : ℝ => α * (u - (N : ℝ) / 2)) α t := by
      simpa using ((hasDerivAt_id t).sub_const ((N : ℝ) / 2)).const_mul α
    have hlinC : HasDerivAt (fun u : ℝ => (2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (u - (N : ℝ) / 2)))
        ((2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ)) t := by
      simpa using hlin.ofReal_comp.const_mul ((2 : ℂ) * ↑Real.pi * Complex.I)
    have hexp := hlinC.cexp
    convert h3C.fun_mul hexp using 1
    dsimp [F']
    ring
  have hF'cont : Continuous F' := by
    dsimp [F']
    have harg : Continuous (fun t : ℝ => Real.pi * t / (N : ℝ)) :=
      (continuous_const.mul continuous_id).div_const _
    have hc1 : Continuous (fun t : ℝ =>
        ((2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
          Real.cos (Real.pi * t / (N : ℝ)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((continuous_const.mul (Real.continuous_sin.comp harg)).mul (Real.continuous_cos.comp harg)))
    have hc2 : Continuous (fun t : ℝ =>
        ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          ((2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ))) :=
      (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp harg).pow 2)).mul continuous_const
    have hc3 : Continuous (fun t : ℝ =>
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.sub continuous_const))))
    exact (hc1.add hc2).mul hc3
  have hF'bound : ∀ t : ℝ, ‖F' t‖ ≤ 4 / (N : ℝ) := by
    intro t
    dsimp [F']
    rw [norm_mul]
    have hphase_norm : ‖Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)))‖ = 1 := by
      have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(α * (t - (N : ℝ) / 2)) =
          ↑(2 * Real.pi * α * (t - (N : ℝ) / 2)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hphase_norm, mul_one]
    have hterm1 : ‖((2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
        Real.cos (Real.pi * t / (N : ℝ)) : ℝ) : ℂ)‖ ≤ Real.pi / (N : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsin2 : 2 * Real.sin (Real.pi * t / (N : ℝ)) * Real.cos (Real.pi * t / (N : ℝ)) =
          Real.sin (2 * (Real.pi * t / (N : ℝ))) := (Real.sin_two_mul _).symm
      have hrw : 2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
          Real.cos (Real.pi * t / (N : ℝ)) =
          (Real.pi / (N : ℝ)) * Real.sin (2 * (Real.pi * t / (N : ℝ))) := by
        rw [← hsin2]; ring
      rw [hrw, abs_mul, abs_of_pos (div_pos Real.pi_pos hNpos)]
      have hs1 : |Real.sin (2 * (Real.pi * t / (N : ℝ)))| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [div_pos Real.pi_pos hNpos]
    have hterm2 : ‖((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ((2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ))‖ ≤ Real.pi / (4 * (N : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsin_sq : |Real.sin (Real.pi * t / (N : ℝ)) ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hs := Real.abs_sin_le_one (Real.pi * t / (N : ℝ))
        nlinarith [abs_le.mp hs]
      have hnorm2 : ‖(2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ)‖ = 2 * Real.pi * |α| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm2]
      have h2piα : 2 * Real.pi * |α| ≤ Real.pi / (4 * (N : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ 2 * Real.pi)
        calc
          2 * Real.pi * |α| ≤ 2 * Real.pi * (1 / (8 * (N : ℝ))) := hmul
          _ = Real.pi / (4 * (N : ℝ)) := by ring
      calc
        |Real.sin (Real.pi * t / (N : ℝ)) ^ 2| * (2 * Real.pi * |α|)
            ≤ 1 * (2 * Real.pi * |α|) := by nlinarith [hsin_sq, mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (abs_nonneg α)]
        _ ≤ Real.pi / (4 * (N : ℝ)) := by linarith
    have hsum_norm : ‖((2 * Real.pi / (N : ℝ) * Real.sin (Real.pi * t / (N : ℝ)) *
        Real.cos (Real.pi * t / (N : ℝ)) : ℝ) : ℂ) +
      ((Real.sin (Real.pi * t / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        ((2 : ℂ) * ↑Real.pi * Complex.I * (α : ℂ))‖ ≤ Real.pi / (N : ℝ) + Real.pi / (4 * (N : ℝ)) :=
      (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hcomb : Real.pi / (N : ℝ) + Real.pi / (4 * (N : ℝ)) = (5 * Real.pi / 4) / (N : ℝ) := by
      field_simp [hNne]; ring
    rw [hcomb] at hsum_norm
    have h5pi : 5 * Real.pi / 4 ≤ 4 := by linarith
    exact hsum_norm.trans (div_le_div_of_nonneg_right h5pi hNpos.le)
  have hS_rew : S * e (-(N : ℝ) * α / 2) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F (n : ℝ) := by
    dsimp [S, e, F]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [mul_assoc, mul_assoc, ← Complex.exp_add]
    congr 2
    congr 1
    ring
  have hmain := main_integral_eval hNnat α hα
  have habel := abel_sum_sub_integral ArithmeticFunction.vonMangoldt F F' N hFN hFderiv hF'cont
  rw [hS_rew, ← hmain, habel, norm_neg]
  have hpsi := psi_err_uniform hRH hN
  have hstep : ∀ k ∈ Finset.range N,
      ‖∫ t in (k : ℝ)..((k : ℝ) + 1),
        (((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n : ℝ) - t : ℝ) : ℂ) * F' t‖ ≤
      ((N : ℝ) / 100000 + 1) * (4 / (N : ℝ)) := by
    intro k hk
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    have hpsik := hpsi k hkN
    have hbound : ∀ t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1),
        ‖(((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n : ℝ) - t : ℝ) : ℂ) * F' t‖ ≤
        ((N : ℝ) / 100000 + 1) * (4 / (N : ℝ)) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hkt : |(k : ℝ) - t| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have htri : |(∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) - t| ≤
          (N : ℝ) / 100000 + 1 := by
        have hid : (∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) - t =
            ((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n) - (k : ℝ)) + ((k : ℝ) - t) := by
          ring
        rw [hid]
        exact (abs_add_le _ _).trans (add_le_add hpsik hkt)
      exact mul_le_mul htri (hF'bound t) (norm_nonneg _) (by positivity)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hlen : |(k : ℝ) + 1 - (k : ℝ)| = 1 := by norm_num
    rw [hlen, mul_one] at hint
    exact hint
  calc
    ‖∑ k ∈ Finset.range N,
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          (((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n : ℝ) - t : ℝ) : ℂ) * F' t‖
        ≤ ∑ k ∈ Finset.range N,
            ‖∫ t in (k : ℝ)..((k : ℝ) + 1),
              (((∑ n ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt n : ℝ) - t : ℝ) : ℂ) * F' t‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, ((N : ℝ) / 100000 + 1) * (4 / (N : ℝ)) :=
          Finset.sum_le_sum hstep
    _ = (N : ℝ) * (((N : ℝ) / 100000 + 1) * (4 / (N : ℝ))) := by simp
    _ = 4 * ((N : ℝ) / 100000 + 1) := by field_simp [hNne]
    _ ≤ (N : ℝ) / 10000 := by linarith

end CentralArcLowerBound

theorem Conjectures.Cuts.Taskf143e4dfd4597af831030634 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ);         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));         have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8);         have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9);         have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10);         have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re;         have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);         ∀ (x13 : ℕ), (7 : ℕ) ≤ x13 → x13 ≤ (10 : ℕ) → ↑x2 / (17 : ℝ) ≤ ∫ (x16 : ℝ) in -x12..x12, x11 x13 x16) := by
  intro hGRH N hN _hEven
  dsimp only
  set w : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n * Real.sin (Real.pi * ↑n / ↑N) ^ 2
  set L : ℕ := Nat.log 2 (101 * N / 800)
  set wf : ℕ → ℝ := fun k => if k = 1 ∨ k = L then 1 / 3 else if k = 2 ∨ k + 1 = L then 2 / 3 else 1
  set e : ℝ → ℂ := fun y => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑y)
  set S : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, ↑(w n) * e (↑n * α)
  set G : ℝ → ℂ := fun α => ∑ k : Fin L, ↑(wf ((k : ℕ) + 1) / ↑(L - 2)) * e (↑((2 : ℕ) ^ ((k : ℕ) + 1)) * α)
  set I : ℕ → ℝ → ℝ := fun d α => (S α ^ 2 * e (-(↑N * α)) * (G α ^ (12 - d) * ((G α - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ d)).re
  set h : ℝ := 1 / (8 * (N : ℝ))
  intro d hd7 hd10
  have hRH := CentralArcLowerBound.riemannZeta_ne_zero_of_grh hGRH
  have hN_big_nat : 10 ^ 22 ≤ N := by omega
  have hN_big : (10 : ℝ) ^ 22 ≤ (N : ℝ) := by exact_mod_cast hN_big_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hL_ge : 71 ≤ L := by
    apply Nat.le_log_of_pow_le (by norm_num : 1 < 2)
    omega
  have hL4 : 4 ≤ L := by omega
  have hLm2_ge : (69 : ℝ) ≤ ((L - 2 : ℕ) : ℝ) := by
    have : 69 ≤ L - 2 := by omega
    exact_mod_cast this
  have hLm2_pos : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := by linarith
  have h2L_le_nat : 2 ^ L ≤ 101 * N / 800 :=
    Nat.pow_log_le_self 2 (by omega : 101 * N / 800 ≠ 0)
  have h2L_le : (2 : ℝ) ^ L ≤ (101 : ℝ) * (N : ℝ) / 800 := by
    have hnat : 800 * 2 ^ L ≤ 101 * N := by
      have := Nat.mul_le_mul_left 800 h2L_le_nat
      omega
    have hR : (800 : ℝ) * (2 : ℝ) ^ L ≤ 101 * (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hG_bound : ∀ α : ℝ, |α| ≤ h → ‖G α - 1‖ ≤ 0.0017 := by
    intro α hα
    have hsum1 : (∑ k : Fin L, ((wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum]
      have hreal : (∑ k : Fin L, wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) = 1 := by
        rw [← Finset.sum_div, CentralArcLowerBound.weights_sum_eq hL4, div_self hLm2_pos.ne']
      rw [hreal, Complex.ofReal_one]
    have hGsub : G α - 1 = ∑ k : Fin L,
        ((wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          (e (((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α) - 1) := by
      dsimp [G]
      conv_lhs => rw [← hsum1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_sub, mul_one]
      congr 2
      push_cast
      rfl
    rw [hGsub]
    have hwf_nonneg : ∀ k : ℕ, 0 ≤ wf k := by
      intro k; dsimp [wf]; split_ifs <;> norm_num
    have htri : ‖∑ k : Fin L,
        ((wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ) : ℝ) : ℂ) *
          (e (((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α) - 1)‖ ≤
        ∑ k : Fin L, (wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) *
          (2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * |α|) := by
      calc
        _ ≤ ∑ k : Fin L, ‖((wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ) : ℝ) : ℂ) *
              (e (((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin L, (wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) *
              (2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * |α|) := by
              apply Finset.sum_le_sum
              intro k _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg (hwf_nonneg _) hLm2_pos.le)]
              have he_arg : e (((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α) =
                  Complex.exp (↑(2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α) * Complex.I) := by
                dsimp [e]; congr 1; push_cast; ring
              rw [he_arg]
              have hle := CentralArcLowerBound.norm_exp_I_mul_sub_one_le
                (2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α)
              have habs : |2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * α| =
                  2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * |α| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
              rw [habs] at hle
              exact mul_le_mul_of_nonneg_left hle (div_nonneg (hwf_nonneg _) hLm2_pos.le)
    have hfactor :
        (∑ k : Fin L, (wf ((k : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) *
          (2 * Real.pi * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) * |α|)) =
        (2 * Real.pi * |α| / ((L - 2 : ℕ) : ℝ)) *
          (∑ k : Fin L, wf ((k : ℕ) + 1) * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor] at htri
    have hsum_pow := CentralArcLowerBound.weights_two_pow_sum_le hL4
    have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
    have hcoeff : 2 * Real.pi * |α| / ((L - 2 : ℕ) : ℝ) ≤ 2 * 3.15 * h / 69 := by
      have hnum : 2 * Real.pi * |α| ≤ 2 * 3.15 * h := by
        have h1 : 2 * Real.pi * |α| ≤ 2 * Real.pi * h :=
          mul_le_mul_of_nonneg_left hα (by positivity)
        have h2 : 2 * Real.pi * h ≤ 2 * 3.15 * h := by
          have hh : 0 ≤ h := by dsimp [h]; positivity
          nlinarith
        linarith
      calc
        2 * Real.pi * |α| / ((L - 2 : ℕ) : ℝ)
            ≤ 2 * 3.15 * h / ((L - 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right hnum hLm2_pos.le
        _ ≤ 2 * 3.15 * h / 69 :=
            div_le_div_of_nonneg_left (by dsimp [h]; positivity) (by norm_num) hLm2_ge
    have hsum_nonneg : 0 ≤ ∑ k : Fin L, wf ((k : ℕ) + 1) * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hwf_nonneg _) (by positivity)
    have hprod_le :
        (2 * Real.pi * |α| / ((L - 2 : ℕ) : ℝ)) *
          (∑ k : Fin L, wf ((k : ℕ) + 1) * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ)) ≤
        (2 * 3.15 * h / 69) * ((7 / 6 : ℝ) * ((101 : ℝ) * (N : ℝ) / 800)) := by
      have h2 : (∑ k : Fin L, wf ((k : ℕ) + 1) * ((2 : ℕ) ^ ((k : ℕ) + 1) : ℝ)) ≤
          (7 / 6 : ℝ) * ((101 : ℝ) * (N : ℝ) / 800) := by
        linarith [hsum_pow, h2L_le]
      exact mul_le_mul hcoeff h2 hsum_nonneg (by dsimp [h]; positivity)
    have hnum_val : (2 * 3.15 * h / 69) * ((7 / 6 : ℝ) * ((101 : ℝ) * (N : ℝ) / 800)) ≤ 0.0017 := by
      dsimp [h]
      have hcancel : (2 * 3.15 * (1 / (8 * (N : ℝ))) / 69) *
          ((7 / 6 : ℝ) * ((101 : ℝ) * (N : ℝ) / 800)) =
          (2 * 3.15 / (8 * 69)) * ((7 / 6 : ℝ) * (101 / 800)) := by
        field_simp [hNne]
      rw [hcancel]
      norm_num
    linarith
  have hpointwise : ∀ α ∈ Set.Icc (-h) h, (4 / 17 : ℝ) * (N : ℝ) ^ 2 ≤ I d α := by
    intro α hαmem
    have hα : |α| ≤ h := abs_le.mpr ⟨hαmem.1, hαmem.2⟩
    have hG := hG_bound α hα
    set z : ℂ := G α
    set wC : ℂ := (z - (1 / 5 : ℂ)) / (4 / 5 : ℂ)
    have hwC_sub : ‖wC - 1‖ ≤ 0.0022 := by
      have hid : wC - 1 = (5 / 4 : ℂ) * (z - 1) := by
        dsimp [wC]; ring
      rw [hid, norm_mul]
      have h54 : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by norm_num
      rw [h54]
      linarith
    have hz_sub : ‖z - 1‖ ≤ 0.0022 := by linarith
    set P : ℂ := z ^ (12 - d) * wC ^ d
    have hP_sub : ‖P - 1‖ ≤ 0.0268 := by
      have hpow := CentralArcLowerBound.norm_prod_pow_sub_one_le
        (by norm_num : (0 : ℝ) ≤ 0.0022) hz_sub hwC_sub (12 - d) d
      have hsum_exp : 12 - d + d = 12 := by omega
      rw [hsum_exp] at hpow
      have hnum : (1 + (0.0022 : ℝ)) ^ 12 - 1 ≤ 0.0268 := by norm_num
      linarith
    set A : ℂ := S α * e (-(N : ℝ) * α / 2)
    set θ : ℝ := (N : ℝ) * α
    set M : ℝ := if θ = 0 then 1 / 2 else Real.sin (Real.pi * θ) / (2 * Real.pi * θ * (1 - θ ^ 2))
    set B : ℝ := (N : ℝ) * M
    have hθ : |θ| ≤ 1 / 8 := by
      dsimp [θ]
      rw [abs_mul, abs_of_pos hNpos]
      have hmul := mul_le_mul_of_nonneg_left hα hNpos.le
      calc
        (N : ℝ) * |α| ≤ (N : ℝ) * h := hmul
        _ = 1 / 8 := by dsimp [h]; field_simp [hNne]
    obtain ⟨hM_lo, hM_hi⟩ := CentralArcLowerBound.M_bounds hθ
    have hA_approx : ‖A - (B : ℂ)‖ ≤ (N : ℝ) / 10000 :=
      CentralArcLowerBound.shifted_S_approx hRH hN_big α hα
    have hB_lo : 0.4945 * (N : ℝ) ≤ B := by dsimp [B]; nlinarith
    have hB_hi : B ≤ 0.508 * (N : ℝ) := by dsimp [B]; nlinarith
    have hB_pos : 0 ≤ B := by linarith
    have hA_norm : ‖A‖ ≤ 0.5082 * (N : ℝ) := by
      have h1 := norm_add_le (A - (B : ℂ)) (B : ℂ)
      simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB_pos] at h1
      linarith
    have hA2_sub_B2 : ‖A ^ 2 - ((B ^ 2 : ℝ) : ℂ)‖ ≤ 0.0002 * (N : ℝ) ^ 2 := by
      have hid : A ^ 2 - ((B ^ 2 : ℝ) : ℂ) = (A - (B : ℂ)) * (A + (B : ℂ)) := by
        push_cast; ring
      rw [hid, norm_mul]
      have hsum_le : ‖A + (B : ℂ)‖ ≤ 1.02 * (N : ℝ) := by
        have h1 := norm_add_le A (B : ℂ)
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB_pos] at h1
        linarith
      have hmul := mul_le_mul hA_approx hsum_le (norm_nonneg _) (by positivity)
      nlinarith
    have hA2_norm : ‖A ^ 2‖ ≤ 0.2583 * (N : ℝ) ^ 2 := by
      rw [norm_pow]
      have hsq : ‖A‖ ^ 2 ≤ (0.5082 * (N : ℝ)) ^ 2 := by nlinarith [norm_nonneg A]
      nlinarith
    have hS2e : S α ^ 2 * e (-(↑N * α)) = A ^ 2 := by
      dsimp [A, e]
      rw [mul_pow]
      congr 1
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have htot : ‖A ^ 2 * P - ((B ^ 2 : ℝ) : ℂ)‖ ≤ 0.0072 * (N : ℝ) ^ 2 := by
      have hid : A ^ 2 * P - ((B ^ 2 : ℝ) : ℂ) = A ^ 2 * (P - 1) + (A ^ 2 - ((B ^ 2 : ℝ) : ℂ)) := by
        ring
      rw [hid]
      have h1 : ‖A ^ 2 * (P - 1)‖ ≤ 0.2583 * (N : ℝ) ^ 2 * 0.0268 := by
        rw [norm_mul]
        exact mul_le_mul hA2_norm hP_sub (norm_nonneg _) (by positivity)
      have h2 := norm_add_le (A ^ 2 * (P - 1)) (A ^ 2 - ((B ^ 2 : ℝ) : ℂ))
      nlinarith
    have hre_err : |I d α - B ^ 2| ≤ 0.0072 * (N : ℝ) ^ 2 := by
      have hIeq : I d α = (A ^ 2 * P).re := by
        dsimp [I, P, z, wC]
        rw [hS2e]
      rw [hIeq]
      have hsub : (A ^ 2 * P).re - B ^ 2 = (A ^ 2 * P - ((B ^ 2 : ℝ) : ℂ)).re := by
        rw [Complex.sub_re, Complex.ofReal_re]
      rw [hsub]
      exact (Complex.abs_re_le_norm _).trans htot
    have hB2_lo : 0.2445 * (N : ℝ) ^ 2 ≤ B ^ 2 := by nlinarith only [hB_lo, hNpos]
    have hre_lo : B ^ 2 - 0.0072 * (N : ℝ) ^ 2 ≤ I d α := by linarith only [(abs_le.mp hre_err).1]
    linarith only [hB2_lo, hre_lo, sq_nonneg (N : ℝ)]
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont_S : Continuous S := by
    dsimp [S]
    refine Finset.induction_on (Finset.Icc 1 N) ?_ ?_
    · simpa using continuous_const
    · intro a s ha ih
      have hrew : (fun α : ℝ => ∑ n ∈ insert a s, (w n : ℂ) * e ((n : ℝ) * α)) =
          (fun α : ℝ => (w a : ℂ) * e ((a : ℝ) * α) + ∑ n ∈ s, (w n : ℂ) * e ((n : ℝ) * α)) := by
        ext α; exact Finset.sum_insert ha
      rw [hrew]
      exact (continuous_const.mul (hcont_e.comp (continuous_const.mul continuous_id))).add ih
  have hcont_G : Continuous G := by
    dsimp [G]
    refine Finset.induction_on (Finset.univ : Finset (Fin L)) ?_ ?_
    · simpa using continuous_const
    · intro a s ha ih
      have hrew : (fun α : ℝ => ∑ k ∈ insert a s, ↑(wf ((k : ℕ) + 1) / ↑(L - 2)) * e (↑((2 : ℕ) ^ ((k : ℕ) + 1)) * α)) =
          (fun α : ℝ => ↑(wf ((a : ℕ) + 1) / ↑(L - 2)) * e (↑((2 : ℕ) ^ ((a : ℕ) + 1)) * α) +
            ∑ k ∈ s, ↑(wf ((k : ℕ) + 1) / ↑(L - 2)) * e (↑((2 : ℕ) ^ ((k : ℕ) + 1)) * α)) := by
        ext α; exact Finset.sum_insert ha
      rw [hrew]
      exact (continuous_const.mul (hcont_e.comp (continuous_const.mul continuous_id))).add ih
  have hcont_I : Continuous (I d) := by
    dsimp [I]
    exact Complex.continuous_re.comp
      (((hcont_S.pow 2).mul (hcont_e.comp ((continuous_const.mul continuous_id).neg))).mul
        ((hcont_G.pow (12 - d)).mul (((hcont_G.sub continuous_const).div_const _).pow d)))
  have hh_pos : 0 ≤ h := by dsimp [h]; positivity
  have hle_int :
      (∫ _α in (-h)..h, ((4 / 17 : ℝ) * (N : ℝ) ^ 2)) ≤ ∫ α in (-h)..h, I d α := by
    apply intervalIntegral.integral_mono_on (by linarith : -h ≤ h)
      intervalIntegrable_const (hcont_I.intervalIntegrable _ _)
    intro α hα
    exact hpointwise α hα
  have hconst_int : (∫ _α in (-h)..h, ((4 / 17 : ℝ) * (N : ℝ) ^ 2)) = (N : ℝ) / 17 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [h]
    field_simp [hNne]
    ring
  exact hconst_int.symm.trans_le hle_int
