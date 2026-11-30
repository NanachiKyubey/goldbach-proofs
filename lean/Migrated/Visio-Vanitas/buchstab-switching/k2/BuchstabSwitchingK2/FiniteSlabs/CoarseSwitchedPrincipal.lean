import BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedMass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Coarse-Step Plain-Linear Switched Principal Mass Soundness (`CoarseSwitchedPrincipal.lean`)

Proves `computeCoarseSmoothedMass_sound`: for every verified coarse cell `c` and even `N`
with `c.a ≤ Real.log N ≤ c.b`, the principal (`χ = 1`) smoothed triple sum
`Real.log N * coarseWindowPrincipalSum N wins S_sw` is upper-bounded by
`((computeCoarseSmoothedMass gs g c.a c.b c.step c.zBin c.yBin c.cutoff wins : ℝ) / SCALE) *
  (modeVolumeX .linear N * (sieveVolume N Zc * (1 + c.sieveGapHi / SCALE)))`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical
open Complex MeasureTheory Set

/-! ## 1. Kernel Bounds, Ramp Strips, and Repeated-Prime Diagonals -/

lemma logSmoothLinearKernelC_re_nonneg {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) :
    0 ≤ (logSmoothLinearKernelC Δ u).re := by
  unfold logSmoothLinearKernelC
  split_ifs with h1 h2 h3
  · exact h1.le
  · rw [Complex.ofReal_re]
    have hl : Real.log u ≤ Δ := by have := Real.log_le_log h1 h3; rwa [Real.log_exp] at this
    exact mul_nonneg h1.le (sub_nonneg.mpr ((div_le_one hΔ).mpr hl))
  · simp
  · simp

lemma logSmoothLinearKernelC_re_eq_zero_of_gt' {Δ u : ℝ} (hΔ : 0 < Δ) (hgt : Real.exp Δ < u) :
    (logSmoothLinearKernelC Δ u).re = 0 := by
  unfold logSmoothLinearKernelC
  have hnot : ¬ u ≤ Real.exp Δ := not_le.mpr hgt
  have hnot1 : ¬ u ≤ 1 := not_le.mpr (lt_of_le_of_lt (Real.one_le_exp hΔ.le) hgt)
  split_ifs <;> simp_all

private lemma sum_union_le_add_p {ι : Type*} [DecidableEq ι] (A B : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hi : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private lemma lt_of_floor_lt {x : ℝ} {n : ℕ} (h : Nat.floor x < n) : x < (n : ℝ) :=
  (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)

lemma logSmoothLinearKernelC_re_le_two {u : ℝ} :
    (logSmoothLinearKernelC (1 / 1000 : ℝ) u).re ≤ 2 := by
  unfold logSmoothLinearKernelC
  split_ifs with h1 h2 h3
  · rw [Complex.ofReal_re]; linarith
  · rw [Complex.ofReal_re]
    have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (le_of_not_ge h2)
    have h1m : 1 - Real.log u / (1 / 1000 : ℝ) ≤ 1 := by
      have : 0 ≤ Real.log u / (1 / 1000 : ℝ) := by positivity
      linarith
    have he2 : Real.exp (1 / 1000 : ℝ) ≤ 2 := by
      have hb := Real.exp_bound (x := (1 / 1000 : ℝ)) (n := 2) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
      have h := (abs_sub_le_iff.mp hb).1; norm_num [Nat.factorial] at h; linarith only [h]
    calc u * (1 - Real.log u / (1 / 1000 : ℝ)) ≤ u * 1 := mul_le_mul_of_nonneg_left h1m h1.le
      _ = u := mul_one u
      _ ≤ 2 := h3.trans he2
  · norm_num
  · norm_num

private lemma pMomCeil10_ge_inv_two (u : ℕ) (hu : 0 < u) :
    1 / (2 * (u : ℝ)) ≤ (pMomCeil10 u : ℝ) / (SCALE : ℝ) := by
  have hS := SCALE_real_pos
  unfold pMomCeil10; dsimp only
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hden : (0 : ℤ) < 40 * (u : ℤ) * (u : ℤ) * (u : ℤ) := by positivity
  have hcd := div_le_div_of_nonneg_right
    (le_ceilDiv_real ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE) hden) hS.le
  have hrew : (((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE : ℤ) : ℝ) /
      ((40 * (u : ℤ) * (u : ℤ) * (u : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) =
      1 / (2 * (u : ℝ)) + 1 / (4 * (u : ℝ) ^ 2) + 13 / (40 * (u : ℝ) ^ 3) := by
    push_cast; field_simp [hS.ne', hu_pos.ne']; ring
  have hcast : ((ceilDiv ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE)
        (40 * (u : ℤ) * (u : ℤ) * (u : ℤ)) + 1 : ℤ) : ℝ) / (SCALE : ℝ) =
      (ceilDiv ((20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE)
        (40 * (u : ℤ) * (u : ℤ) * (u : ℤ)) : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by push_cast; ring
  rw [hrew] at hcd; rw [hcast]
  have hpos1 : 0 ≤ 1 / (4 * (u : ℝ) ^ 2) + 13 / (40 * (u : ℝ) ^ 3) + 1 / (SCALE : ℝ) := by positivity
  linarith only [hcd, hpos1]

/-- Ramp-strip inner `r`-sum bound: for any `yS ≥ 300`, `q > 0`, `s > 0`, `N > 0`,
    and any prime set `R ⊆ (⌊exp yS⌋, ∞)`,
    `∑ r ∈ R, (logSmoothLinearKernelC (1/1000) ((q*r*s)/N)).re ≤ (N / (q*s)) * (pMomCeil10 yS / SCALE) * exp (2/1000)`. -/
theorem sum_ramp_strip_r_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {R : Finset ℕ} {yS q s N : ℕ}
    (hy300 : 300 ≤ yS) (hq : 0 < q) (hs : 0 < s) (hN : 0 < N)
    (hR : ∀ r ∈ R, r.Prime ∧ Real.exp (yS : ℝ) < (r : ℝ)) :
    let Δ : ℝ := 1 / 1000
    (∑ r ∈ R, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
      ((N : ℝ) / ((q : ℝ) * (s : ℝ))) * ((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
  intro Δ
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set U : ℝ := (N : ℝ) / ((q : ℝ) * (s : ℝ))
  have hU_pos : 0 < U := div_pos hNR (mul_pos hqR hsR)
  have hpM_ge := pMomCeil10_ge_inv_two yS (by omega)
  have hpM_nn : 0 ≤ (pMomCeil10 yS : ℝ) / (SCALE : ℝ) := (by positivity : (0 : ℝ) ≤ 1 / (2 * (yS : ℝ))).trans hpM_ge
  have harg : ∀ r : ℕ, ((q * r * s : ℕ) : ℝ) / (N : ℝ) = (r : ℝ) / U := fun r => by
    dsimp [U]; push_cast; field_simp [hNR.ne', hqR.ne', hsR.ne']
  set L := Nat.floor (Real.exp (yS : ℝ))
  set M₀ := Nat.floor U
  set M₁ := Nat.floor (U * Real.exp Δ)
  -- Filter `R` to `r ≤ M₁` (all `r > M₁` have `r / U > exp Δ` hence kernel `= 0`!)
  have hfilt : (∑ r ∈ R, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) =
      ∑ r ∈ R.filter (fun r => r ≤ M₁), (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [harg r]
    split_ifs with hle
    · rfl
    · symm
      have hgt : U * Real.exp Δ < (r : ℝ) :=
        lt_of_floor_lt (x := U * Real.exp Δ) (by omega : M₁ < r)
      exact (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos ((lt_div_iff₀ hU_pos).mpr (by rw [mul_comm]; exact hgt))).symm
  rw [hfilt]
  by_cases hempty : M₁ ≤ L
  · have h0 : R.filter (fun r => r ≤ M₁) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hr hle
      have hgtL : L < r := Nat.floor_lt (Real.exp_pos _).le |>.mpr (hR r hr).2
      omega
    rw [h0, Finset.sum_empty]; positivity
  push Not at hempty
  have hUexp_gt : Real.exp (yS : ℝ) < U * Real.exp Δ := by
    have hL1 : Real.exp (yS : ℝ) < ((L + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have h1 : ((L + 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hempty
    exact hL1.trans_le (h1.trans (Nat.floor_le (by positivity)))
  have hlogU_gt : (yS : ℝ) - Δ < Real.log U := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hUexp_gt
    rw [Real.log_exp, Real.log_mul hU_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hlogU60 : (60 : ℝ) ≤ Real.log U := by
    have : (300 : ℝ) ≤ (yS : ℝ) := by exact_mod_cast hy300
    dsimp [Δ] at hlogU_gt; linarith
  have hsub_all : R.filter (fun r => r ≤ M₁) ⊆
      (Finset.Icc 2 M₀).filter Nat.Prime ∪ (Finset.Ioc M₀ M₁).filter Nat.Prime := fun r hr => by
    have hr1 := (Finset.mem_filter.mp hr).1
    have hle1 := (Finset.mem_filter.mp hr).2
    have hpr := (hR r hr1).1
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases h0 : r ≤ M₀
    · exact Or.inl ⟨⟨hpr.two_le, h0⟩, hpr⟩
    · exact Or.inr ⟨⟨by omega, hle1⟩, hpr⟩
  have htail := sum_logSmoothLinear_tail_le hGRH hU_pos hlogU60
  have htail_dom : (6 / 10000 : ℝ) / Real.log U ≤
      ((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1) := by
    have hexp_ge : 2 * Δ ≤ Real.exp (2 * Δ) - 1 := by linarith [Real.add_one_le_exp (2 * Δ)]
    have hy300R : (300 : ℝ) ≤ (yS : ℝ) := by exact_mod_cast hy300
    have hratio : (299 / 300 : ℝ) * (yS : ℝ) ≤ Real.log U := by dsimp [Δ] at hlogU_gt; linarith
    have hinv : (299 / 300 : ℝ) * (1 / (2 * Real.log U)) ≤ 1 / (2 * (yS : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hnum : (6 / 10000 : ℝ) / Real.log U ≤ (299 / 300 : ℝ) * (1 / (2 * Real.log U)) * (2 * Δ) := by
      dsimp [Δ]; field_simp [(by linarith : Real.log U ≠ 0)]; norm_num
    exact hnum.trans (mul_le_mul (hinv.trans hpM_ge) hexp_ge (by positivity) hpM_nn)
  by_cases hM0_le : M₀ ≤ L
  · -- Part A is EMPTY since every `r ∈ R` satisfies `L < r`!
    have hsub_B : R.filter (fun r => r ≤ M₁) ⊆ (Finset.Ioc M₀ M₁).filter Nat.Prime := fun r hr => by
      have hr1 := (Finset.mem_filter.mp hr).1
      have hgtL : L < r := Nat.floor_lt (Real.exp_pos _).le |>.mpr (hR r hr1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_filter.mp hr).2⟩, (hR r hr1).1⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun _ _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _).trans htail
    have h2 : U * ((6 / 10000 : ℝ) / Real.log U) ≤ U * (((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1)) :=
      mul_le_mul_of_nonneg_left htail_dom hU_pos.le
    have h3 : 0 ≤ U * ((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) := mul_nonneg hU_pos.le hpM_nn
    linarith only [h1, h2, h3]
  · push Not at hM0_le
    have hU_gt_ey : Real.exp (yS : ℝ) < U := by
      have h1 : Real.exp (yS : ℝ) < ((L + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      have h2 : ((L + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM0_le
      exact h1.trans_le (h2.trans (Nat.floor_le hU_pos.le))
    have hlogU_ge_y : (yS : ℝ) ≤ Real.log U := ((Real.lt_log_iff_exp_lt hU_pos).mpr hU_gt_ey).le
    have hpartA : (∑ r ∈ (Finset.Icc 2 M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re) ≤
        U * ((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) := by
      have heq : ∑ r ∈ (Finset.Icc 2 M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re =
          (∑ r ∈ (Finset.Icc 2 M₀).filter Nat.Prime, (r : ℝ)) / U := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle1 : (r : ℝ) / U ≤ 1 := (div_le_one hU_pos).mpr ((Nat.cast_le.mpr hrI.2).trans (Nat.floor_le hU_pos.le))
        unfold logSmoothLinearKernelC; simp [div_pos hr_pos hU_pos, hle1]
      rw [heq, div_le_iff₀ hU_pos]
      have hpm := sum_primes_le_pMomCeil10 hGRH (by omega : 60 ≤ yS) hlogU_ge_y hU_pos
      linarith only [hpm]
    have hsum_le :
        (∑ r ∈ R.filter (fun r => r ≤ M₁), (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re) ≤
        (∑ r ∈ (Finset.Icc 2 M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re) +
        (∑ r ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _).trans
        (sum_union_le_add_p _ _ _ fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _)
    have hpartB : (∑ r ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((r : ℝ) / U)).re) ≤
        U * ((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1) := by
      calc _ ≤ U * ((6 / 10000 : ℝ) / Real.log U) := htail
        _ ≤ U * (((pMomCeil10 yS : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1)) :=
            mul_le_mul_of_nonneg_left htail_dom hU_pos.le
        _ = _ := by ring
    linarith only [hsum_le, hpartA, hpartB]

/-- Elementary telescoping bound: `∑_{p ∈ Ioc M K} 1 / p^2 ≤ 1 / M` for any `1 ≤ M`. -/
lemma sum_inv_sq_Ioc_le {M K : ℕ} (hM : 1 ≤ M) :
    (∑ p ∈ Finset.Ioc M K, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
  by_cases hle : K ≤ M
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hle), Finset.sum_empty]; positivity
  push Not at hle
  have hstep : ∀ p ∈ Finset.Ioc M K, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) := fun p hp => by
    have hp1 : M < p := (Finset.mem_Ioc.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast, div_sub_div _ _ (by linarith : (p : ℝ) - 1 ≠ 0) hp_pos.ne', one_mul, mul_one,
      show (p : ℝ) - ((p : ℝ) - 1) = 1 by ring]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hp_pos) (by nlinarith)
  have htel_aux : ∀ d : ℕ, ∑ p ∈ Finset.Ioc M (M + d), (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) =
      1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ) := by
    intro d; induction d with
    | zero => simp
    | succ d' ih =>
      have hI : Finset.Ioc M (M + (d' + 1)) = insert (M + (d' + 1)) (Finset.Ioc M (M + d')) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hni : M + (d' + 1) ∉ Finset.Ioc M (M + d') := by simp
      rw [hI, Finset.sum_insert hni, ih]
      have hsub : M + (d' + 1) - 1 = M + d' := by omega
      rw [hsub]; ring
  have htel : ∑ p ∈ Finset.Ioc M K, (1 / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) = 1 / (M : ℝ) - 1 / (K : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle.le
    exact htel_aux d
  have h1 := (Finset.sum_le_sum hstep).trans htel.le
  have hK_nn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  linarith only [h1, hK_nn]

/-- Bounds the repeated-prime diagonal (`q = r ∨ r = s ∨ q = s`) for ANY single window `w`
    with `q, r, s > exp(300)` by `6 * N * exp(1/1000) * (2 / 20^20)`! -/
theorem repeated_primes_window_le
    {N : ℕ} (hN : 0 < N) {Q R S : Finset ℕ}
    (hQ : ∀ q ∈ Q, Real.exp 300 < (q : ℝ))
    (hR : ∀ r ∈ R, Real.exp 300 < (r : ℝ))
    (_hS : ∀ s ∈ S, Real.exp 300 < (s : ℝ)) :
    let Δ : ℝ := 1 / 1000
    (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        if (q = r ∨ r = s ∨ q = s) then
          (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
        else 0) ≤
      (N : ℝ) * (24 / (20 : ℝ) ^ 20) := by
  intro Δ
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have he300_ge : (20 : ℝ) ^ 20 ≤ Real.exp 300 :=
    (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by norm_num))
  set L300 := Nat.floor (Real.exp 300)
  have hL300_ge : (20 : ℝ) ^ 20 / 2 ≤ (L300 : ℝ) := by
    have h1 : Real.exp 300 - 1 < (L300 : ℝ) := by linarith [Nat.lt_floor_add_one (Real.exp 300)]
    have h2 : (20 : ℝ) ^ 20 / 2 ≤ (20 : ℝ) ^ 20 - 1 := by norm_num
    linarith
  have hL300_pos : 1 ≤ L300 := by
    have : (1 : ℝ) < (L300 : ℝ) := by
      have : (1 : ℝ) < (20 : ℝ) ^ 20 / 2 := by norm_num
      linarith
    exact_mod_cast this.le
  -- Bound ONE pair-equality sum `∑_{p ∈ A, t ∈ B} kernel(p^2 * t / N) ≤ N * (8 / 20^20)`!
  have hpair_eq : ∀ (A B : Finset ℕ), (∀ p ∈ A, Real.exp 300 < (p : ℝ)) →
      (∑ p ∈ A, ∑ t ∈ B, (logSmoothLinearKernelC Δ (((p * p * t : ℕ) : ℝ) / (N : ℝ))).re) ≤
        (N : ℝ) * (8 / (20 : ℝ) ^ 20) := fun A B hA => by
    set Kmax := max L300 (A.sup id)
    have hA_sub : A ⊆ Finset.Ioc L300 Kmax := fun p hp =>
      Finset.mem_Ioc.mpr ⟨Nat.floor_lt (Real.exp_pos _).le |>.mpr (hA p hp),
        le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
    have hinner : ∀ p ∈ A,
        (∑ t ∈ B, (logSmoothLinearKernelC Δ (((p * p * t : ℕ) : ℝ) / (N : ℝ))).re) ≤
        (4 * (N : ℝ)) * (1 / (p : ℝ) ^ 2) := fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (Real.exp_pos 300) (hA p hp)
      set Tmax := Nat.floor ((N : ℝ) * Real.exp Δ / ((p : ℝ) ^ 2))
      have hfilt : (∑ t ∈ B, (logSmoothLinearKernelC Δ (((p * p * t : ℕ) : ℝ) / (N : ℝ))).re) =
          ∑ t ∈ B.filter (fun t => 1 ≤ t ∧ t ≤ Tmax), (logSmoothLinearKernelC Δ (((p * p * t : ℕ) : ℝ) / (N : ℝ))).re := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs with h
        · rfl
        · symm
          by_cases ht0 : t = 0
          · subst ht0; unfold logSmoothLinearKernelC; simp
          · have hgtR : (N : ℝ) * Real.exp Δ / ((p : ℝ) ^ 2) < (t : ℝ) :=
              lt_of_floor_lt (x := (N : ℝ) * Real.exp Δ / ((p : ℝ) ^ 2)) (by omega : Tmax < t)
            have hu : Real.exp Δ < ((p * p * t : ℕ) : ℝ) / (N : ℝ) := by
              rw [lt_div_iff₀ hNR]; push_cast
              have := (div_lt_iff₀ (sq_pos_of_pos hp_pos)).mp hgtR
              nlinarith [sq (p : ℝ)]
            exact (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hu).symm
      rw [hfilt]
      have hsubT : B.filter (fun t => 1 ≤ t ∧ t ≤ Tmax) ⊆ Finset.Icc 1 Tmax := fun t ht =>
        Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2
      have hhe2 : Real.exp Δ ≤ 2 := by
        have hb := Real.exp_bound (x := Δ) (n := 2) (by dsimp [Δ]; rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
        have h := (abs_sub_le_iff.mp hb).1; dsimp [Δ] at h; norm_num [Nat.factorial] at h; linarith only [h]
      calc _ ≤ ∑ _t ∈ B.filter (fun t => 1 ≤ t ∧ t ≤ Tmax), (2 : ℝ) :=
            Finset.sum_le_sum fun _ _ => logSmoothLinearKernelC_re_le_two
        _ ≤ ∑ _t ∈ Finset.Icc 1 Tmax, (2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by norm_num
        _ = (Tmax : ℝ) * 2 := by simp
        _ ≤ ((N : ℝ) * Real.exp Δ / (p : ℝ) ^ 2) * 2 :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
        _ ≤ ((N : ℝ) * 2 / (p : ℝ) ^ 2) * 2 := by gcongr
        _ = (4 * (N : ℝ)) * (1 / (p : ℝ) ^ 2) := by ring
    calc _ ≤ ∑ p ∈ A, (4 * (N : ℝ)) * (1 / (p : ℝ) ^ 2) := Finset.sum_le_sum hinner
      _ = (4 * (N : ℝ)) * ∑ p ∈ A, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (4 * (N : ℝ)) * ∑ p ∈ Finset.Ioc L300 Kmax, (1 : ℝ) / (p : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by positivity) (by positivity)
      _ ≤ (4 * (N : ℝ)) * (1 / (L300 : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hL300_pos) (by positivity)
      _ ≤ (4 * (N : ℝ)) * (2 / (20 : ℝ) ^ 20) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
          linarith only [hL300_ge]
      _ = (N : ℝ) * (8 / (20 : ℝ) ^ 20) := by ring
  -- Split `q = r ∨ r = s ∨ q = s` into 3 union bounds!
  have hpt_le : ∀ q ∈ Q, ∀ r ∈ R, ∀ s ∈ S,
      (if (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
      (if q = r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) +
      (if r = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) +
      (if q = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) := fun q _ r _ s _ => by
    have hnn := logSmoothLinearKernelC_re_nonneg hΔ_pos (((q * r * s : ℕ) : ℝ) / (N : ℝ))
    generalize (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re = x at hnn ⊢
    have h01 : 0 ≤ if q = r then x else 0 := by split_ifs <;> linarith
    have h02 : 0 ≤ if r = s then x else 0 := by split_ifs <;> linarith
    have h03 : 0 ≤ if q = s then x else 0 := by split_ifs <;> linarith
    by_cases h123 : q = r ∨ r = s ∨ q = s
    · simp only [h123, ↓reduceIte]
      rcases h123 with h1 | h2 | h3
      · have : (if q = r then x else 0) = x := by simp only [h1, ↓reduceIte]
        linarith
      · have : (if r = s then x else 0) = x := by simp only [h2, ↓reduceIte]
        linarith
      · have : (if q = s then x else 0) = x := by simp only [h3, ↓reduceIte]
        linarith
    · simp only [h123, ↓reduceIte]; linarith
  have hsplit3 :
      (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S,
        if (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
      (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) +
      (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if r = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) +
      (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hpt_le q hq r hr s hs
  have h1_le : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
      (N : ℝ) * (8 / (20 : ℝ) ^ 20) := by
    have hle : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
        ∑ q ∈ Q, ∑ s ∈ S, (logSmoothLinearKernelC Δ (((q * q * s : ℕ) : ℝ) / (N : ℝ))).re := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hqR : q ∈ R
      · rw [Finset.sum_eq_single q (fun r _ hr => by simp [Ne.symm hr]) (fun h => (h hqR).elim)]; simp
      · rw [Finset.sum_eq_zero fun r hr => by simp [show q ≠ r from fun h => hqR (h ▸ hr)]]
        exact logSmoothLinearKernelC_re_nonneg hΔ_pos _
    exact hle.trans (hpair_eq Q S hQ)
  have h2_le : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if r = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
      (N : ℝ) * (8 / (20 : ℝ) ^ 20) := by
    have hle : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if r = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
        ∑ r ∈ R, ∑ q ∈ Q, (logSmoothLinearKernelC Δ (((r * r * q : ℕ) : ℝ) / (N : ℝ))).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => ?_
      by_cases hrS : r ∈ S
      · rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h hrS).elim)]
        simp only [↓reduceIte, show q * r * r = r * r * q by ring]; exact le_rfl
      · rw [Finset.sum_eq_zero fun s hs => by simp [show r ≠ s from fun h => hrS (h ▸ hs)]]
        exact logSmoothLinearKernelC_re_nonneg hΔ_pos _
    exact hle.trans (hpair_eq R Q hR)
  have h3_le : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
      (N : ℝ) * (8 / (20 : ℝ) ^ 20) := by
    have hle : (∑ q ∈ Q, ∑ r ∈ R, ∑ s ∈ S, if q = s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) ≤
        ∑ q ∈ Q, ∑ r ∈ R, (logSmoothLinearKernelC Δ (((q * q * r : ℕ) : ℝ) / (N : ℝ))).re := by
      refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
      by_cases hqS : q ∈ S
      · rw [Finset.sum_eq_single q (fun s _ hs => by simp [Ne.symm hs]) (fun h => (h hqS).elim)]
        simp only [↓reduceIte, show q * r * q = q * q * r by ring]; exact le_rfl
      · rw [Finset.sum_eq_zero fun s hs => by simp [show q ≠ s from fun h => hqS (h ▸ hs)]]
        exact logSmoothLinearKernelC_re_nonneg hΔ_pos _
    exact hle.trans (hpair_eq Q R hQ)
  linarith only [hsplit3, h1_le, h2_le, h3_le]

/-! ## 2. Boundary Edge Slice (`qLow + 2 * rLow = b`) & `sumTripleMassK_sound` -/

/-- Bounds ALL boundary edge-slice triples `(q, r, s)` in 4-bin super-cells `(j4, k4)`
    with `qLow + 2 * rLow = b` (skipped by `Nat.ble b (qLow + 2 * rLow)` in `sumTripleMassK`)! -/
theorem edge_slice_qLow_2rLow_eq_b_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N b h4 z4 maxJ4 lastR4 : ℕ}
    (hN : 0 < N) (hb3684 : 3684 ≤ b) (hh4 : 8 ≤ h4) (hz4_300 : 300 ≤ z4 * h4)
    (hlogN_hi : Real.log (N : ℝ) ≤ (b : ℝ)) :
    let Δ : ℝ := 1 / 1000
    (∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4,
      ∑ k4 ∈ Finset.Icc j4 lastR4,
        if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then
          ∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
            ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
        else 0) ≤
      (N : ℝ) * (1 / (4 * (b : ℝ) * (SCALE : ℝ))) := by
  intro Δ
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  -- For each fixed `(j4, k4)` with `j4 ≤ k4` and `qLow + 2 * rLow = b`:
  -- bound the inner `(q, r, s)` sum by `N * (252 / (300 * SCALE * b^2))`!
  have hcell_bd : ∀ j4 ∈ Finset.Icc (z4 + 1) maxJ4, ∀ k4 ∈ Finset.Icc j4 lastR4,
      (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b →
      (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
        ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
          ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
            (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
      (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2)) := by
    intro j4 hj4 k4 hk4 heq_b
    set qLow := (j4 - 1) * h4
    set rLow := (k4 - 1) * h4
    have hj4_ge : z4 + 1 ≤ j4 := (Finset.mem_Icc.mp hj4).1
    have hk4_ge : j4 ≤ k4 := (Finset.mem_Icc.mp hk4).1
    have hqLow300 : 300 ≤ qLow := le_trans hz4_300 (Nat.mul_le_mul_right h4 (by omega))
    have hqLow_le_rLow : qLow ≤ rLow := Nat.mul_le_mul_right h4 (by omega)
    have hrLow300 : 300 ≤ rLow := hqLow300.trans hqLow_le_rLow
    have h3r_ge_b : b ≤ 3 * rLow := by omega
    have hqLowR : (300 : ℝ) ≤ (qLow : ℝ) := by exact_mod_cast hqLow300
    have hrLowR : (b : ℝ) / 3 ≤ (rLow : ℝ) := by
      have : (b : ℝ) ≤ 3 * (rLow : ℝ) := by exact_mod_cast h3r_ge_b
      linarith
    have hrLow300R : (300 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hrLow300
    set Q_nar := (Finset.Ioc (Nat.floor (Real.exp (qLow : ℝ))) (Nat.floor (Real.exp ((qLow : ℝ) + Δ)))).filter Nat.Prime
    set R_nar := (Finset.Ioc (Nat.floor (Real.exp (rLow : ℝ))) (Nat.floor (Real.exp ((rLow : ℝ) + Δ)))).filter Nat.Prime
    have hnarrow_q := sum_inv_primes_narrow_le hGRH hqLowR
    have hnarrow_r := sum_inv_primes_narrow_le hGRH hrLow300R
    have hfilt_qr :
        (∑ q ∈ binPrimes qLow (j4 * h4),
          ∑ r ∈ (binPrimes rLow (k4 * h4)).filter (fun r => q < r),
            ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
        ∑ q ∈ Q_nar, ∑ r ∈ R_nar,
          ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) := by
      have hterm_zero : ∀ q ∈ binPrimes qLow (j4 * h4), ∀ r ∈ (binPrimes rLow (k4 * h4)).filter (fun r => q < r),
          (∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
          if q ∈ Q_nar ∧ r ∈ R_nar then ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) else 0 := by
        intro q hq r hr
        have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        have hqpr := (Finset.mem_filter.mp hq).2
        have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hrpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpr.1.pos
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpr.1.pos
        have hq_gt : Real.exp (qLow : ℝ) < (q : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hqI.1)
        have hr_gt : Real.exp (rLow : ℝ) < (r : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hrI.1)
        set U₀ : ℝ := (N : ℝ) / ((q : ℝ) * (r : ℝ))
        have hU₀_pos : 0 < U₀ := div_pos hNR (mul_pos hq_pos hr_pos)
        by_cases hem : Nat.floor (U₀ * Real.exp Δ) ≤ r
        · rw [Finset.Ioc_eq_empty (not_lt.mpr hem), Finset.filter_empty, Finset.sum_empty]
          split_ifs <;> positivity
        push Not at hem
        have hr_lt_Uexp : (r : ℝ) < U₀ * Real.exp Δ :=
          (Nat.cast_lt.mpr hem).trans_le (Nat.floor_le (by positivity))
        have hlogq_gt : (qLow : ℝ) < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt
        have hlogr_gt : (rLow : ℝ) < Real.log (r : ℝ) := (Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt
        have hlog_sum : Real.log (q : ℝ) + 2 * Real.log (r : ℝ) < (b : ℝ) + Δ := by
          have h1 := Real.log_lt_log hr_pos hr_lt_Uexp
          dsimp [U₀] at h1
          rw [Real.log_mul (div_pos hNR (mul_pos hq_pos hr_pos)).ne' (Real.exp_pos _).ne',
            Real.log_div hNR.ne' (mul_pos hq_pos hr_pos).ne', Real.log_mul hq_pos.ne' hr_pos.ne', Real.log_exp] at h1
          linarith only [h1, hlogN_hi]
        have hb_cast : (b : ℝ) = (qLow : ℝ) + 2 * (rLow : ℝ) := by
          rw [← heq_b]; push_cast; ring
        have hq_in : q ∈ Q_nar := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqI.1,
          Nat.le_floor ((Real.log_le_iff_le_exp hq_pos).mp (by linarith))⟩, hqpr.1⟩
        have hr_in : r ∈ R_nar := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrI.1,
          Nat.le_floor ((Real.log_le_iff_le_exp hr_pos).mp (by linarith))⟩, hrpr.1⟩
        simp only [hq_in, hr_in, and_self, ↓reduceIte]
        have hU₀_lt_r : U₀ < (r : ℝ) := by
          have hlogU : Real.log U₀ < Real.log (r : ℝ) := by
            dsimp [U₀]; rw [Real.log_div hNR.ne' (mul_pos hq_pos hr_pos).ne', Real.log_mul hq_pos.ne' hr_pos.ne']
            linarith only [hlogN_hi, hb_cast, hlogq_gt, hlogr_gt]
          exact (Real.log_lt_log_iff hU₀_pos hr_pos).mp hlogU
        have hfl_le_r : Nat.floor U₀ ≤ r := Nat.floor_le_of_le hU₀_lt_r.le
        have hsub_tail : (Finset.Ioc r (Nat.floor (U₀ * Real.exp Δ))).filter Nat.Prime ⊆
            (Finset.Ioc (Nat.floor U₀) (Nat.floor (U₀ * Real.exp Δ))).filter Nat.Prime := fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hs ⊢; exact ⟨⟨by omega, hs.1.2⟩, hs.2⟩
        have harg : ∀ s : ℕ, ((q * r * s : ℕ) : ℝ) / (N : ℝ) = (s : ℝ) / U₀ := fun s => by
          dsimp [U₀]; push_cast; field_simp [hNR.ne', hq_pos.ne', hr_pos.ne']
        have hlogU_gt : (rLow : ℝ) - Δ < Real.log U₀ := by
          have h1 := Real.log_lt_log hr_pos hr_lt_Uexp
          rw [Real.log_mul hU₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
        have htail := sum_logSmoothLinear_tail_le hGRH hU₀_pos (by dsimp [Δ] at hlogU_gt; linarith)
        have h67 : (6 / 10000 : ℝ) / Real.log U₀ ≤ (7 / 10000 : ℝ) / (rLow : ℝ) := by
          rw [div_le_div_iff₀ (by dsimp [Δ] at hlogU_gt; linarith) (by linarith)]
          dsimp [Δ] at hlogU_gt; linarith
        simp_rw [harg]
        exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub_tail fun _ _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _).trans htail).trans
          (mul_le_mul_of_nonneg_left h67 hU₀_pos.le)
      have h1 := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => hterm_zero q hq r hr
      refine h1.trans ?_
      -- Drop `binPrimes` filter to `Q_nar × R_nar` (since `q ∈ Q_nar ∧ r ∈ R_nar` is inside the `if`)!
      have hq_le :
          (∑ q ∈ binPrimes qLow (j4 * h4), ∑ r ∈ (binPrimes rLow (k4 * h4)).filter (fun r => q < r),
            if q ∈ Q_nar ∧ r ∈ R_nar then ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) else 0) ≤
          ∑ q ∈ (binPrimes qLow (j4 * h4)).filter (fun q => q ∈ Q_nar),
            ∑ r ∈ ((binPrimes rLow (k4 * h4)).filter (fun r => q < r)).filter (fun r => r ∈ R_nar),
              ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hq' : q ∈ Q_nar
        · simp only [hq', true_and, ↓reduceIte, Finset.sum_filter]; exact le_rfl
        · simp [hq']
      refine hq_le.trans ?_
      calc ∑ q ∈ (binPrimes qLow (j4 * h4)).filter (fun q => q ∈ Q_nar),
              ∑ r ∈ ((binPrimes rLow (k4 * h4)).filter (fun r => q < r)).filter (fun r => r ∈ R_nar),
                ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ))
          ≤ ∑ q ∈ (binPrimes qLow (j4 * h4)).filter (fun q => q ∈ Q_nar),
              ∑ r ∈ R_nar, ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) :=
            Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => (Finset.mem_filter.mp hr).2)
                (fun _ _ _ => by positivity)
        _ ≤ ∑ q ∈ Q_nar, ∑ r ∈ R_nar, ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hfactor :
        (∑ q ∈ Q_nar, ∑ r ∈ R_nar, ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * ((7 / 10000 : ℝ) / (rLow : ℝ))) =
        (N : ℝ) * ((7 / 10000 : ℝ) / (rLow : ℝ)) * (∑ q ∈ Q_nar, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ R_nar, (1 : ℝ) / (r : ℝ)) := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    refine hfilt_qr.trans ?_
    rw [hfactor]
    have hmul1 : (∑ q ∈ Q_nar, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ R_nar, (1 : ℝ) / (r : ℝ)) ≤ (2 * Δ / (qLow : ℝ)) * (2 * Δ / (rLow : ℝ)) :=
      mul_le_mul hnarrow_q hnarrow_r (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hS := SCALE_real_pos
    have hqLow_pos : (0 : ℝ) < (qLow : ℝ) := by linarith
    have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := by linarith
    calc (N : ℝ) * ((7 / 10000 : ℝ) / (rLow : ℝ)) * (∑ q ∈ Q_nar, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ R_nar, (1 : ℝ) / (r : ℝ))
        = (N : ℝ) * ((7 / 10000 : ℝ) / (rLow : ℝ)) * ((∑ q ∈ Q_nar, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ R_nar, (1 : ℝ) / (r : ℝ))) := by ring
      _ ≤ (N : ℝ) * ((7 / 10000 : ℝ) / (rLow : ℝ)) * ((2 * Δ / (qLow : ℝ)) * (2 * Δ / (rLow : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul1 (by positivity)
      _ = (N : ℝ) * ((28 / (SCALE : ℝ)) / ((qLow : ℝ) * (rLow : ℝ) ^ 2)) := by
          dsimp [Δ]; unfold SCALE; field_simp [hqLow_pos.ne', hrLow_pos.ne']; ring
      _ ≤ (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hNR.le
          have hden_le : 300 * ((b : ℝ) / 3) ^ 2 ≤ (qLow : ℝ) * (rLow : ℝ) ^ 2 :=
            mul_le_mul hqLowR (pow_le_pow_left₀ (by positivity) hrLowR 2) (by positivity) hqLow_pos.le
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hstep : 28 * (300 * (b : ℝ) ^ 2) ≤ 252 * ((qLow : ℝ) * (rLow : ℝ) ^ 2) := by nlinarith
          have hmulS := mul_le_mul_of_nonneg_right hstep hS.le
          linarith
  have hS := SCALE_real_pos
  -- Swap `∑ j4, ∑ k4` so `k4` is outer; for each `k4`, at most ONE `j4` satisfies `(j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b`,
  -- and every such `k4` lies in `Finset.Icc 1 (b / 16 + 1)`!
  have hsum_le :
      (∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4,
        if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then
          ∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
            ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
        else 0) ≤
      ∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc 1 lastR4,
        if j4 ≤ k4 ∧ (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then
          (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2))
        else 0 := by
    refine Finset.sum_le_sum fun j4 hj4 => ?_
    have hj4_1 : 1 ≤ j4 := by have := (Finset.mem_Icc.mp hj4).1; omega
    have hsub : Finset.Icc j4 lastR4 ⊆ Finset.Icc 1 lastR4 := fun k hk => by
      simp only [Finset.mem_Icc] at hk ⊢; omega
    refine (Finset.sum_le_sum fun k4 hk4 => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity)
    have hjk : j4 ≤ k4 := (Finset.mem_Icc.mp hk4).1
    by_cases heq : (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b
    · simp only [heq, hjk, and_self, ↓reduceIte]; exact hcell_bd j4 hj4 k4 hk4 heq
    · simp [heq]
  refine hsum_le.trans ?_
  rw [Finset.sum_comm]
  have hinner_k : ∀ k4 ∈ Finset.Icc 1 lastR4,
      (∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4,
        if j4 ≤ k4 ∧ (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then
          (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2))
        else 0) ≤
      if k4 ≤ b / 16 + 1 then (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2)) else 0 := fun k4 hk4 => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set S_j := (Finset.Icc (z4 + 1) maxJ4).filter (fun j4 => j4 ≤ k4 ∧ (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b)
    by_cases hemp : S_j = ∅
    · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; split_ifs <;> positivity
    · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hj0' := Finset.mem_filter.mp hj0
      have hk_le : k4 ≤ b / 16 + 1 := by
        have h1 : 2 * ((k4 - 1) * 8) ≤ 2 * ((k4 - 1) * h4) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k4 - 1) hh4)
        omega
      have hcard1 : S_j.card ≤ 1 := Finset.card_le_one.mpr fun a ha b' hb' => by
        have ha' := Finset.mem_filter.mp ha
        have hb'' := Finset.mem_filter.mp hb'
        have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha'.1).1; omega
        have hb1 : 1 ≤ b' := by have := (Finset.mem_Icc.mp hb''.1).1; omega
        have heq_mul : (a - 1) * h4 = (b' - 1) * h4 := by omega
        have heq_sub : a - 1 = b' - 1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < h4) heq_mul
        omega
      simp only [hk_le, ↓reduceIte]
      have hcR : (S_j.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
      calc (S_j.card : ℝ) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hcR (by positivity)
        _ = _ := one_mul _
  have h1 := Finset.sum_le_sum hinner_k
  refine h1.trans ?_
  rw [← Finset.sum_filter]
  have hsub_k : (Finset.Icc 1 lastR4).filter (fun k4 => k4 ≤ b / 16 + 1) ⊆ Finset.Icc 1 (b / 16 + 1) := fun k hk => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; exact ⟨hk.1.1, hk.2⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_k
    (f := fun _ => (N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2)))
    (fun _ _ _ => by positivity)
  refine h2.trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hk_cnt : ((b / 16 + 1 : ℕ) : ℝ) ≤ (b : ℝ) / 15 := by
    have h1 : 15 * (b / 16 + 1) ≤ b := by omega
    have h2 : (15 : ℝ) * ((b / 16 + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast h1
    linarith
  have hS := SCALE_real_pos
  calc ((b / 16 + 1 : ℕ) : ℝ) * ((N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2)))
      ≤ ((b : ℝ) / 15) * ((N : ℝ) * ((252 : ℝ) / (300 * (SCALE : ℝ) * (b : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hk_cnt (by positivity)
    _ = (N : ℝ) * (252 / (4500 * (b : ℝ) * (SCALE : ℝ))) := by field_simp [hb_pos.ne', hS.ne']; ring
    _ ≤ (N : ℝ) * (1 / (4 * (b : ℝ) * (SCALE : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hNR.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) < (b : ℝ) * (SCALE : ℝ) := by positivity
        nlinarith

/-- Inductive soundness of the inner `k4`-loop `sumTripleMassK` over `[kStart, kStart + rem)`. -/
theorem sumTripleMassK_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid gs.primes2980 g = true)
    {a b h4 j4 N : ℕ} {mj : ℤ}
    (hh4 : h4 = 4 * g.step) (hab : a ≤ b) (hN : 0 < N)
    (hlogN_lo : (a : ℝ) ≤ Real.log (N : ℝ)) (hlogN_hi : Real.log (N : ℝ) ≤ (b : ℝ))
    (hj4_ge : 2 ≤ j4) (hj4_300 : 300 ≤ (j4 - 1) * h4)
    (hmj_nn : 0 ≤ mj)
    (hmj_bd : (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4), (1 : ℝ) / (q : ℝ)) ≤ (mj : ℝ) / (SCALE : ℝ))
    (rem kStart : ℕ) (acc : ℤ) (hacc_nn : 0 ≤ acc)
    (hk_ge : j4 ≤ kStart)
    (hk_max : ∀ k4, kStart ≤ k4 → k4 < kStart + rem → 4 * k4 ≤ g.maxBin ∧ 4 * k4 * g.step ≤ 60000) :
    let Δ : ℝ := 1 / 1000
    let out := sumTripleMassK gs g a b h4 j4 mj ((j4 - 1) * h4) rem kStart acc
    0 ≤ out ∧
    (acc : ℝ) / (2 * (SCALE : ℝ) ^ 3) +
      (∑ k4 ∈ Finset.Ico kStart (kStart + rem),
        if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then
          (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
            ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) /
            ((N : ℝ) * Real.exp (2 * Δ))
        else 0) ≤
      (out : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by
  intro Δ
  have hS := SCALE_real_pos
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprimes : checkOddPrimes2980 gs.primes2980 = true := by
    have h := hGrids; unfold checkCoarseSharedGrids at h; simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1
  induction rem generalizing kStart acc with
  | zero =>
    simp [sumTripleMassK, hacc_nn]
  | succ rem' ih =>
    unfold sumTripleMassK; dsimp only
    set qLow := (j4 - 1) * h4
    set rLow := (kStart - 1) * h4
    by_cases hstop : Nat.ble b (qLow + 2 * rLow) = true
    · simp only [hstop, ↓reduceIte]
      have hge_b : b ≤ qLow + 2 * rLow := Nat.ble_eq.mp hstop
      have hsum0 : (∑ k4 ∈ Finset.Ico kStart (kStart + (rem' + 1)),
          if qLow + 2 * ((k4 - 1) * h4) < b then
            (∑ q ∈ binPrimes qLow (j4 * h4),
              ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
                ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                  (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) /
              ((N : ℝ) * Real.exp (2 * Δ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun k4 hk4 => ?_
        have hk_ge' : kStart ≤ k4 := (Finset.mem_Ico.mp hk4).1
        have hle_r : rLow ≤ (k4 - 1) * h4 := Nat.mul_le_mul_right h4 (by omega)
        have hnot : ¬ (qLow + 2 * ((k4 - 1) * h4) < b) := by omega
        simp [hnot]
      rw [hsum0, add_zero]
      exact ⟨hacc_nn, le_rfl⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hlt_b : qLow + 2 * rLow < b := by
        have : ¬ (b ≤ qLow + 2 * rLow) := fun h => hstop (Nat.ble_eq.mpr h); omega
      have hk_m := hk_max kStart le_rfl (by omega)
      have hmk := checkGridMass4Range_sound hGRH hprimes hg (by omega : 2 ≤ kStart) hk_m.1 hk_m.2
      rw [← hh4] at hmk
      set mk := g.mass4Tab.get kStart
      set sumJK := (j4 + kStart) * h4
      set uLow := if Nat.ble a (sumJK + rLow) then rLow else a - sumJK
      set uHigh := b - qLow - rLow
      set kept := pMomCeil10 uLow
      set diffUR := uHigh - rLow
      set remF := if Nat.ble diffUR 12 then (pMomFloor10 rLow * getListIntD gs.expNegEven13 diffUR) / SCALE else 0
      -- Prove `bltInt remF kept = true` AND the single-cell `(j4, kStart)` bound!
      have hrLow300 : 300 ≤ rLow := le_trans hj4_300 (Nat.mul_le_mul_right h4 (by omega))
      -- Get `bltInt remF kept = true` cleanly via a dummy `q, r` or directly from `sum_logSmoothLinear_Ioc_le`!
      -- Even simpler: pick `q₀ = Nat.floor (Real.exp qLow) + 1`, `r₀ = Nat.floor (Real.exp rLow) + 1`?
      -- Wait: `qLow < log q₀ ≤ qLow + 1 ≤ j4 * h4` (since `h4 ≥ 8`)!
      have hblt_and_cell :
          bltInt remF kept = true ∧
          (∑ q ∈ binPrimes qLow (j4 * h4),
            ∑ r ∈ (binPrimes rLow (kStart * h4)).filter (fun r => q < r),
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) /
            ((N : ℝ) * Real.exp (2 * Δ)) ≤
          (((if j4 == kStart then (1 : ℤ) else 2) * mj * mk * (kept - remF) : ℤ) : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by
        have hh4_ge8 : 8 ≤ h4 := by
          have hg' := hg; unfold checkSingleCoarseGrid at hg'
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg'; omega
        have hblt : bltInt remF kept = true := by
          set q0 := Nat.floor (Real.exp (qLow : ℝ)) + 1
          set r0 := Nat.floor (Real.exp (rLow : ℝ)) + 1
          have hq0_gt : Real.exp (qLow : ℝ) < (q0 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (Real.exp (qLow : ℝ))
          have hr0_gt : Real.exp (rLow : ℝ) < (r0 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (Real.exp (rLow : ℝ))
          have hq0_le : Real.log (q0 : ℝ) ≤ (j4 * h4 : ℕ) := by
            have h1 : (q0 : ℝ) ≤ Real.exp (qLow : ℝ) + 1 := by
              have := Nat.floor_le (Real.exp_pos (qLow : ℝ)).le; dsimp [q0]; push_cast; linarith
            have h2 : Real.exp (qLow : ℝ) + 1 ≤ Real.exp ((j4 * h4 : ℕ) : ℝ) := by
              have he1 : Real.exp (qLow : ℝ) * 2 ≤ Real.exp ((j4 * h4 : ℕ) : ℝ) := by
                have hdiff : ((j4 * h4 : ℕ) : ℝ) = (qLow : ℝ) + (h4 : ℝ) := by
                  dsimp [qLow]; rw [Nat.sub_mul, one_mul]; rw [Nat.cast_sub (Nat.le_mul_of_pos_left h4 (by omega))]; ring
                rw [hdiff, Real.exp_add]
                have h2le : (2 : ℝ) ≤ (h4 : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ h4 + 1)
                exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (h4 : ℝ)]) (Real.exp_pos _).le
              linarith [Real.one_le_exp (Nat.cast_nonneg qLow)]
            exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega))).mpr (h1.trans h2)
          have hr0_le : Real.log (r0 : ℝ) ≤ (kStart * h4 : ℕ) := by
            have h1 : (r0 : ℝ) ≤ Real.exp (rLow : ℝ) + 1 := by
              have := Nat.floor_le (Real.exp_pos (rLow : ℝ)).le; dsimp [r0]; push_cast; linarith
            have h2 : Real.exp (rLow : ℝ) + 1 ≤ Real.exp ((kStart * h4 : ℕ) : ℝ) := by
              have he1 : Real.exp (rLow : ℝ) * 2 ≤ Real.exp ((kStart * h4 : ℕ) : ℝ) := by
                have hdiff : ((kStart * h4 : ℕ) : ℝ) = (rLow : ℝ) + (h4 : ℝ) := by
                  dsimp [rLow]; rw [Nat.sub_mul, one_mul]; rw [Nat.cast_sub (Nat.le_mul_of_pos_left h4 (by omega))]; ring
                rw [hdiff, Real.exp_add]
                have h2le : (2 : ℝ) ≤ (h4 : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ h4 + 1)
                exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (h4 : ℝ)]) (Real.exp_pos _).le
              linarith [Real.one_le_exp (Nat.cast_nonneg rLow)]
            exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (by omega))).mpr (h1.trans h2)
          have hqr_hi : Real.log (q0 : ℝ) + Real.log (r0 : ℝ) ≤ (sumJK : ℝ) := by
            have hsum : (sumJK : ℝ) = ((j4 * h4 : ℕ) : ℝ) + ((kStart * h4 : ℕ) : ℝ) := by
              dsimp [sumJK]; push_cast; ring
            linarith
          exact (sum_logSmoothLinear_Ioc_le hGRH hGrids hrLow300 hlt_b hab hN hlogN_lo hlogN_hi hq0_gt hr0_gt hqr_hi).1
        refine ⟨hblt, ?_⟩
        have hdiff_nn : (0 : ℝ) ≤ ((kept - remF : ℤ) : ℝ) / (SCALE : ℝ) := by
          have hlt : remF < kept := by simpa [bltInt_eq] using hblt
          exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ kept - remF)) hS.le
        have hinner_qr :
            (∑ q ∈ binPrimes qLow (j4 * h4),
              ∑ r ∈ (binPrimes rLow (kStart * h4)).filter (fun r => q < r),
                ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                  (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
            (N : ℝ) * Real.exp (2 * Δ) * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) *
              (∑ q ∈ binPrimes qLow (j4 * h4), ∑ r ∈ (binPrimes rLow (kStart * h4)).filter (fun r => q < r),
                (1 : ℝ) / ((q : ℝ) * (r : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r hr => ?_
          have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          have hqpr := (Finset.mem_filter.mp hq).2
          have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
          have hrpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
          have hq_gt : Real.exp (qLow : ℝ) < (q : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hqI.1)
          have hr_gt : Real.exp (rLow : ℝ) < (r : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hrI.1)
          have hq_le : Real.log (q : ℝ) ≤ ((j4 * h4 : ℕ) : ℝ) :=
            (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hqpr.1.pos)).mpr ((Nat.cast_le.mpr hqI.2).trans (Nat.floor_le (Real.exp_pos _).le))
          have hr_le : Real.log (r : ℝ) ≤ ((kStart * h4 : ℕ) : ℝ) :=
            (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hrpr.1.pos)).mpr ((Nat.cast_le.mpr hrI.2).trans (Nat.floor_le (Real.exp_pos _).le))
          have hqr_hi : Real.log (q : ℝ) + Real.log (r : ℝ) ≤ (sumJK : ℝ) := by
            have : (sumJK : ℝ) = ((j4 * h4 : ℕ) : ℝ) + ((kStart * h4 : ℕ) : ℝ) := by dsimp [sumJK]; push_cast; ring
            linarith
          have hbd := (sum_logSmoothLinear_Ioc_le hGRH hGrids hrLow300 hlt_b hab hN hlogN_lo hlogN_hi hq_gt hr_gt hqr_hi).2
          calc _ ≤ ((N : ℝ) / ((q : ℝ) * (r : ℝ))) * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := hbd
            _ = (N : ℝ) * Real.exp (2 * Δ) * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * (1 / ((q : ℝ) * (r : ℝ))) := by ring
        have hpair_bd :
            (∑ q ∈ binPrimes qLow (j4 * h4), ∑ r ∈ (binPrimes rLow (kStart * h4)).filter (fun r => q < r),
                (1 : ℝ) / ((q : ℝ) * (r : ℝ))) ≤
            (((if j4 == kStart then (1 : ℤ) else 2) : ℝ) / 2) * ((mj : ℝ) / (SCALE : ℝ)) * ((mk : ℝ) / (SCALE : ℝ)) := by
          by_cases heq : j4 = kStart
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, Int.cast_one]
            -- Ordered pairs `q < r` in the SAME bin `B` satisfy `2 * ∑_{q < r} 1/(q*r) ≤ (∑ 1/q)^2`!
            set B := binPrimes qLow (j4 * h4)
            have hsym : 2 * (∑ q ∈ B, ∑ r ∈ B.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) ≤
                (∑ q ∈ B, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ B, (1 : ℝ) / (r : ℝ)) := by
              have hprod_eq : (∑ q ∈ B, (1 : ℝ) / (q : ℝ)) * (∑ r ∈ B, (1 : ℝ) / (r : ℝ)) =
                  ∑ q ∈ B, ∑ r ∈ B, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
              have hswap_lt : (∑ q ∈ B, ∑ r ∈ B.filter (fun r => r < q), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) =
                  ∑ q ∈ B, ∑ r ∈ B.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ)) := by
                simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by
                  by_cases h : r < q <;> simp [h, mul_comm]
              have hpt_split : (∑ q ∈ B, ∑ r ∈ B.filter (fun r => q < r), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) +
                  (∑ q ∈ B, ∑ r ∈ B.filter (fun r => r < q), (1 : ℝ) / ((q : ℝ) * (r : ℝ))) ≤
                  ∑ q ∈ B, ∑ r ∈ B, (1 : ℝ) / ((q : ℝ) * (r : ℝ)) := by
                simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun r _ => ?_
                by_cases h1 : q < r
                · have h2 : ¬ r < q := by omega
                  simp [h1, h2]
                · by_cases h2 : r < q
                  · simp [h1, h2]
                  · simp [h1, h2]; positivity
              rw [hprod_eq]; linarith
            have hsq := mul_le_mul hmj_bd hmk.2 (Finset.sum_nonneg fun _ _ => by positivity)
              (div_nonneg (by exact_mod_cast hmj_nn) hS.le)
            linarith
          · have hbf : (j4 == kStart) = false := beq_false_of_ne heq
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            have h1 : (∑ q ∈ binPrimes qLow (j4 * h4), ∑ r ∈ (binPrimes rLow (kStart * h4)).filter (fun r => q < r),
                  (1 : ℝ) / ((q : ℝ) * (r : ℝ))) ≤
                (∑ q ∈ binPrimes qLow (j4 * h4), (1 : ℝ) / (q : ℝ)) *
                (∑ r ∈ binPrimes rLow (kStart * h4), (1 : ℝ) / (r : ℝ)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun q _ => ?_
              rw [Finset.mul_sum]
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans_eq ?_
              refine Finset.sum_congr rfl fun r _ => by ring
            have h2 := mul_le_mul hmj_bd hmk.2 (Finset.sum_nonneg fun _ _ => by positivity)
              (div_nonneg (by exact_mod_cast hmj_nn) hS.le)
            linarith
        rw [div_le_iff₀ (mul_pos hNR (Real.exp_pos _))]
        have hrew : (((if j4 == kStart then (1 : ℤ) else 2) * mj * mk * (kept - remF) : ℤ) : ℝ) / (2 * (SCALE : ℝ) ^ 3) *
              ((N : ℝ) * Real.exp (2 * Δ)) =
            (N : ℝ) * Real.exp (2 * Δ) * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) *
              ((((if j4 == kStart then (1 : ℤ) else 2) : ℝ) / 2) * ((mj : ℝ) / (SCALE : ℝ)) * ((mk : ℝ) / (SCALE : ℝ))) := by
          push_cast; field_simp [hS.ne']
        rw [hrew]
        exact hinner_qr.trans (mul_le_mul_of_nonneg_left hpair_bd (by positivity))
      rcases hblt_and_cell with ⟨hblt, hcell⟩
      simp only [hblt, ↓reduceIte]
      set w : ℤ := if j4 == kStart then 1 else 2
      have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> decide
      have hdiff_nnZ : 0 ≤ kept - remF := by
        have hlt : remF < kept := by simpa [bltInt_eq] using hblt
        omega
      have haccNext_nn : 0 ≤ acc + w * mj * mk * (kept - remF) :=
        add_nonneg hacc_nn (mul_nonneg (mul_nonneg (mul_nonneg hw_nn hmj_nn) hmk.1) hdiff_nnZ)
      have hih := ih (kStart + 1) (acc + w * mj * mk * (kept - remF)) haccNext_nn (by omega)
        (fun k4 h1 h2 => hk_max k4 (by omega) (by omega))
      refine ⟨hih.1, ?_⟩
      have hIco_split : Finset.Ico kStart (kStart + (rem' + 1)) =
          insert kStart (Finset.Ico (kStart + 1) ((kStart + 1) + rem')) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hni : kStart ∉ Finset.Ico (kStart + 1) ((kStart + 1) + rem') := by simp
      rw [hIco_split, Finset.sum_insert hni]
      have hlt_b' : qLow + 2 * ((kStart - 1) * h4) < b := hlt_b
      simp only [hlt_b', ↓reduceIte]
      have hcast_acc : ((acc + w * mj * mk * (kept - remF) : ℤ) : ℝ) / (2 * (SCALE : ℝ) ^ 3) =
          (acc : ℝ) / (2 * (SCALE : ℝ) ^ 3) +
          ((w * mj * mk * (kept - remF) : ℤ) : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by push_cast; ring
      have hih2 := hih.2
      rw [hcast_acc] at hih2
      linarith only [hcell, hih2]

/-! ## 3. Master Principal Mass Theorem (`computeCoarseSmoothedMass_sound`) -/

set_option maxHeartbeats 1600000 in
/-- **Master Principal (`χ = 1`) Smoothed Mass Soundness (`computeCoarseSmoothedMass_sound`)**:
    Bounds `Real.log N * coarseWindowPrincipalSum N wins S_sw` by
    `((computeCoarseSmoothedMass ... : ℝ) / SCALE) * (modeVolumeX .linear N * (sieveVolume N Zc * (1 + c.sieveGapHi / SCALE)))`! -/
theorem computeCoarseSmoothedMass_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {g : CoarsePrimeGrid} (hg_mem : g ∈ gs.grids)
    {a b step zBin yBin cutoff ordCap N : ℕ}
    (hg_step : g.step = step)
    (hGridMax : 3 * b ≤ 5 * g.maxBin * g.step)
    (hstep : 2 ≤ step) (ha3684 : 3684 ≤ a) (hab : a ≤ b) (hb57600 : b ≤ 57600)
    (hz4 : 4 ≤ zBin) (hz_mod4 : zBin % 4 = 0) (hy_mod4 : yBin % 4 = 0) (hcut_mod4 : cutoff % 4 = 0)
    (hzy4 : zBin + 4 ≤ yBin) (hy_ord : yBin ≤ ordCap)
    (hcap : 5 * ordCap * step ≤ 3 * a)
    (hZ300 : 300 ≤ zBin * step) (hcut_lt_y : cutoff * step + 1 ≤ yBin * step)
    (heven : Even N) (hN : 0 < N) (hlogN_lo : (a : ℝ) ≤ Real.log (N : ℝ)) (hlogN_hi : Real.log (N : ℝ) ≤ (b : ℝ))
    {S_sw : FinDivSieve N} {sieveGapHi : ℤ} (hsg_nn : 0 ≤ sieveGapHi)
    (hS_pr : S_sw.primesIn (allOddSievePrimes N (Real.exp ((cutoff * step : ℕ) : ℝ))))
    (hS_mainQ : ∀ q : ℕ, q.Prime → 3 ≤ q → ¬ q ∣ N → Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) →
      0 ≤ S_sw.mainNotDvd q ∧
      S_sw.mainNotDvd q ≤
        sieveVolume N (Real.exp ((cutoff * step : ℕ) : ℝ)) *
          (if (q : ℝ) ≤ Real.exp ((cutoff * step : ℕ) : ℝ) then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) *
          (1 + (sieveGapHi : ℝ) / (SCALE : ℝ)))
    (hsLe : ∀ w ∈ buildCoarseFamilyWindows b step zBin yBin, w.sLoU ≤ w.sHiU) :
    let wins := buildCoarseFamilyWindows b step zBin yBin
    let Zc := Real.exp ((cutoff * step : ℕ) : ℝ)
    Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S_sw ≤
      ((computeCoarseSmoothedMass gs g a b step zBin yBin cutoff wins : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX .linear (N : ℝ) * (sieveVolume N Zc * (1 + (sieveGapHi : ℝ) / (SCALE : ℝ)))) := by
  intro wins Zc
  set Δ : ℝ := 1 / 1000
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hS := SCALE_real_pos
  have hS_posZ : (0 : ℤ) < SCALE := SCALE_pos
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hprimes : checkOddPrimes2980 gs.primes2980 = true := hGrids'.1.1.1.1.1.1.1.1
  have hg : checkSingleCoarseGrid gs.primes2980 g = true := List.all_eq_true.mp hGrids'.2 g hg_mem
  have hexp2Δ_mant : gs.expTwoDeltaHi = (expSciHiRat 2 1000).mant := hGrids'.1.1.1.1.1.2
  have hexp2Δ_exp : (expSciHiRat 2 1000).exp10 = -10 := hGrids'.1.1.1.1.2
  have hexp2Δ_bd : Real.exp (2 * Δ) ≤ (gs.expTwoDeltaHi : ℝ) / (SCALE : ℝ) := by
    have hm := (expSciHiRat_mem (num := 2) (den := 1000) (by decide) (by decide)).2
    unfold SciHi.val at hm
    rw [← hexp2Δ_mant, hexp2Δ_exp] at hm
    have hpow : (10 : ℝ) ^ (-10 : ℤ) = (SCALE : ℝ)⁻¹ := by unfold SCALE; norm_num
    rw [hpow, ← div_eq_mul_inv] at hm
    have harg : (2 : ℝ) * Δ = ((2 : ℤ) : ℝ) / ((1000 : ℕ) : ℝ) := by dsimp [Δ]; norm_num
    rwa [harg]
  have hMsw_nn : 0 ≤ sieveVolume N Zc * (1 + (sieveGapHi : ℝ) / (SCALE : ℝ)) :=
    mul_nonneg (sieveVolume_pos_of_even heven Zc).le (add_nonneg zero_le_one (div_nonneg (by exact_mod_cast hsg_nn) hS.le))
  set M_sw : ℝ := sieveVolume N Zc * (1 + (sieveGapHi : ℝ) / (SCALE : ℝ))
  have hSp_fac : ∀ q : ℕ, Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) →
      (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) ≤ ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) := fun q hq => by
    have hS2 : (2 : ℝ) < (SCALE : ℝ) := by unfold SCALE; norm_num
    split_ifs
    · have hq_gtS : (SCALE : ℝ) < (q : ℝ) := by
        have h1 : (SCALE : ℝ) < (20 : ℝ) ^ 20 := by unfold SCALE; norm_num
        have h2 : (20 : ℝ) ^ 20 ≤ Real.exp ((zBin * step : ℕ) : ℝ) :=
          (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 3 * 20 ≤ zBin * step)))
        linarith
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [le_div_iff₀ (by linarith)]; linarith
  have hSp_ge1 : ∀ q : ℕ, Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) →
      (1 : ℝ) ≤ (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := fun q hq => by
    split_ifs
    · have hq_gt2 : (2 : ℝ) < (q : ℝ) := by
        have h1 : (2 : ℝ) < (20 : ℝ) ^ 20 := by norm_num
        have h2 : (20 : ℝ) ^ 20 ≤ Real.exp ((zBin * step : ℕ) : ℝ) :=
          (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 3 * 20 ≤ zBin * step)))
        linarith
      rw [one_le_div (by linarith)]; linarith
    · exact le_rfl
  have hS_main_le : ∀ q : ℕ, q.Prime → ¬ q ∣ N → Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) →
      0 ≤ S_sw.mainNotDvd q ∧
      S_sw.mainNotDvd q ≤ M_sw * (if (q : ℝ) ≤ Zc then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) := fun q hpr hnd hgt => by
    have hq3 : 3 ≤ q := by
      have h1 : (3 : ℝ) < (20 : ℝ) ^ 20 := by norm_num
      have h2 : (20 : ℝ) ^ 20 ≤ Real.exp ((zBin * step : ℕ) : ℝ) :=
        (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : 3 * 20 ≤ zBin * step)))
      have : (3 : ℝ) < (q : ℝ) := lt_trans (lt_of_lt_of_le h1 h2) hgt
      exact_mod_cast this.le
    have h := hS_mainQ q hpr hq3 hnd hgt
    refine ⟨h.1, h.2.trans ?_⟩
    have hrew : sieveVolume N Zc * (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) * (1 + (sieveGapHi : ℝ) / (SCALE : ℝ)) =
        M_sw * (if (q : ℝ) ≤ Zc then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1) := by dsimp [M_sw]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hMsw_nn
    split_ifs with hle
    · have hsp := hSp_fac q hgt; simp only [hle, ↓reduceIte] at hsp; exact hsp
    · exact le_rfl
  have hS_main_all : ∀ q : ℕ, q.Prime → ¬ q ∣ N → Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) →
      S_sw.mainNotDvd q ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) := fun q hpr hnd hgt => by
    have h := (hS_main_le q hpr hnd hgt).2
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hMsw_nn)
    split_ifs
    · exact div_le_div_of_nonneg_right (by linarith) (by unfold SCALE; norm_num)
    · rw [le_div_iff₀ (by unfold SCALE; norm_num)]; linarith
  have hy_le_b : yBin * step ≤ b := by
    have : yBin * step ≤ ordCap * step := Nat.mul_le_mul_right step hy_ord
    rw [Nat.mul_assoc] at hcap; omega
  have hw_props := buildCoarseFamilyWindows_props (N := N) hstep hZ300 hzy4 hy_le_b hb57600 hcut_lt_y hS_pr hsLe
  -- Split `coarseWindowPrincipalSum N wins S_sw` into `IntDist + Ramp + Rep`!
  let S_int : CoarseWindowU → Finset ℕ := fun w =>
    (coarseWinS N w).filter (fun s => (w.sLoU : ℝ) / 100000 < Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ (w.sHiU : ℝ) / 100000)
  let S_ramp : CoarseWindowU → Finset ℕ := fun w =>
    (coarseWinS N w).filter (fun s => ¬ ((w.sLoU : ℝ) / 100000 < Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ (w.sHiU : ℝ) / 100000))
  let winIntDist : CoarseWindowU → ℝ := fun w =>
    (1 / (w.facDen : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_int w,
      if ¬ (q = r ∨ r = s ∨ q = s) then
        (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
      else 0
  let winRep : CoarseWindowU → ℝ := fun w =>
    (1 / (w.facDen : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_int w,
      if (q = r ∨ r = s ∨ q = s) then
        (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
      else 0
  let winRamp : CoarseWindowU → ℝ := fun w =>
    (1 / (w.facDen : ℝ)) * ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_ramp w,
      coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
  have hsplit_prin :
      coarseWindowPrincipalSum N wins S_sw =
        (wins.map winIntDist).sum + (wins.map winRep).sum + (wins.map winRamp).sum := by
    have hwin_eq : ∀ w : CoarseWindowU,
        (1 / (w.facDen : ℝ)) *
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q) =
        winIntDist w + winRep w + winRamp w := fun w => by
      dsimp [winIntDist, winRep, winRamp]
      rw [← mul_add, ← mul_add]; congr 1
      have hsr : ∀ q r : ℕ,
          (∑ s ∈ coarseWinS N w, coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q) =
          (∑ s ∈ S_int w, (if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0)) +
          (∑ s ∈ S_int w, (if (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0)) +
          (∑ s ∈ S_ramp w, coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q) := fun q r => by
        rw [← Finset.sum_filter_add_sum_filter_not (coarseWinS N w) (fun s => (w.sLoU : ℝ) / 100000 < Real.log (s : ℝ) ∧ Real.log (s : ℝ) ≤ (w.sHiU : ℝ) / 100000)]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := (Finset.mem_filter.mp hs).2
        have hws1 : coarseWinWS w s = 1 := trapezoidWindow_eq_one_of_mem_Icc (by norm_num) hs'.1.le hs'.2
        rw [hws1, one_mul]
        by_cases h : q = r ∨ r = s ∨ q = s <;> simp [h]
      simp_rw [hsr, Finset.sum_add_distrib]
    have hmap_add : ∀ (ws : List CoarseWindowU) (f g h : CoarseWindowU → ℝ),
        (ws.map fun w => f w + g w + h w).sum = (ws.map f).sum + (ws.map g).sum + (ws.map h).sum := by
      intro ws f g h; induction ws with
      | nil => simp
      | cons w tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    unfold coarseWindowPrincipalSum
    have hrew : (wins.map fun w => (1 / (w.facDen : ℝ)) *
        ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q) =
        wins.map fun w => winIntDist w + winRep w + winRamp w :=
      List.map_congr_left fun w _ => hwin_eq w
    rw [hrew, hmap_add]
  -- Now unfold `computeCoarseSmoothedMass` into its exact integer pieces!
  unfold computeCoarseSmoothedMass; dsimp only
  set h4 := 4 * step
  set z4 := zBin / 4
  set y4 := yBin / 4
  set c4 := cutoff / 4
  set lastQ4 := b / (3 * h4) + 1
  set lastR4 := (b / h4 - z4) / 2 + 1
  set maxJ4 := if Nat.ble lastQ4 y4 then y4 else lastQ4
  set d30 : ℤ := 2 * SCALE * SCALE
  set b2Z : ℤ := ((2 * b : ℕ) : ℤ)
  set cLim4 := if Nat.ble c4 y4 then c4 else y4
  set foldRes := (List.range (maxJ4 - z4)).foldl (fun (acc : ℤ × ℤ × ℤ) dj =>
    let j4 := z4 + 1 + dj
    let mj := g.mass4Tab.get j4
    let qLow := (j4 - 1) * h4
    let kStart := if Nat.ble (y4 + 1) j4 then j4 else y4 + 1
    let kCount := if Nat.ble kStart lastR4 then lastR4 - kStart + 1 else 0
    let rowSum := sumTripleMassK gs g a b h4 j4 mj qLow kCount kStart 0
    if Nat.ble j4 y4 then
      let om := ceilDiv (b2Z * rowSum) d30
      let spAdd := if Nat.ble j4 cLim4 then ceilDiv om (SCALE - 2) else 0
      (acc.1, acc.2.1 + om, acc.2.2 + spAdd)
    else
      (acc.1 + rowSum, acc.2.1, acc.2.2)) ((0 : ℤ), (0 : ℤ), (0 : ℤ))
  set zeroMed := ceilDiv (b2Z * foldRes.1) d30
  set centre10 := zeroMed + ceilDiv (foldRes.2.1 + foldRes.2.2) 2
  set topBU := 100000 * b + 100
  set stripsS := wins.foldl (fun acc w =>
    let st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
    let stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then
                 st0 + harmonicsHiU w.sHiU (w.sHiU + 1000)
               else st0
    let qm := harmonicsHiU w.qLoU w.qHiU
    let facHi := (GridI.ofRatParts 1 w.facDen).hi
    acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) 0
  set strips10 := ceilDiv (stripsS * b2Z * pMomCeil10 (yBin * step)) SCALE
  set repeats10 := ceilDiv ((6 * b : ℕ) : ℤ) (SCALE - 1)
  -- Piece A: Bound `Real.log N * (wins.map winRamp).sum` by `M_sw * (SCALE/(SCALE-2)) * (N/2) * (strips10 / SCALE) * exp (2*Δ)`!
  have hRamp_bd :
      Real.log (N : ℝ) * (wins.map winRamp).sum ≤
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) *
          ((strips10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
    have hfold_ramp : ∀ (ws : List CoarseWindowU) (acc : ℤ),
        (∀ w ∈ ws, w ∈ wins) → 0 ≤ acc →
        let outS := ws.foldl (fun acc w =>
          let st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
          let stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then
                       st0 + harmonicsHiU w.sHiU (w.sHiU + 1000)
                     else st0
          let qm := harmonicsHiU w.qLoU w.qHiU
          let facHi := (GridI.ofRatParts 1 w.facDen).hi
          acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) acc
        0 ≤ outS ∧
        (ws.map winRamp).sum ≤
          M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
            ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
            (((outS - acc : ℤ) : ℝ) / (SCALE : ℝ)) := by
      intro ws; induction ws with
      | nil => intro acc _ hacc; simp [hacc]
      | cons w tl ih =>
        intro acc hsub hacc
        have hw_in : w ∈ wins := hsub w (List.mem_cons_self ..)
        obtain ⟨hfd, hqLoZ, hrLoY, hsLoY, hqHiB, _, hsHiB, hqLo6, hqRat, _, _, _, _, hsLo30, hsRat, _⟩ :=
          hw_props.2 w hw_in
        set st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
        set stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then st0 + harmonicsHiU w.sHiU (w.sHiU + 1000) else st0
        set qm := harmonicsHiU w.qLoU w.qHiU
        set facHi := (GridI.ofRatParts 1 w.facDen).hi
        have hw_sLe : w.sLoU ≤ w.sHiU := hsLe w hw_in
        have hq_harm := sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH hqLo6 hqRat
        have hst0_harm := sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH (by omega : 6000000 ≤ w.sLoU - 1000) (by omega : w.sLoU < 2 ^ 20 * (w.sLoU - 1000))
        have hst1_harm := sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH (by omega : 6000000 ≤ w.sHiU) (by omega : w.sHiU + 1000 < 2 ^ 20 * w.sHiU)
        have hstF_nn : 0 ≤ stF := by dsimp [stF]; split_ifs <;> omega
        have hfac_mem := (GridI.ofRatParts_mem 1 hfd).2
        have hfac_nn : 0 ≤ facHi := nonneg_of_div_scale_nonneg ((by positivity : (0 : ℝ) ≤ (1 : ℝ) / (w.facDen : ℝ)).trans (by simpa using hfac_mem))
        have hstep_nn : 0 ≤ ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE :=
          ceilDiv_nonneg_local (mul_nonneg hfac_nn (ceilDiv_nonneg_local (mul_nonneg hq_harm.1 hstF_nn) hS_posZ)) hS_posZ
        -- Bound `winRamp w`!
        have hwin_r : winRamp w ≤
            M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
              ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
              ((ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE : ℝ) / (SCALE : ℝ)) := by
          dsimp [winRamp]
          have hyS300 : 300 ≤ yBin * step := le_trans hZ300 (Nat.mul_le_mul_right step (by omega))
          have hpm_nn : 0 ≤ (pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ) :=
            (by positivity : (0 : ℝ) ≤ 1 / (2 * ((yBin * step : ℕ) : ℝ))).trans (pMomCeil10_ge_inv_two _ (by omega))
          have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
          -- Drop `coarseWinWS ≤ 1` and `S_sw.mainNotDvd q ≤ M_sw * (SCALE/(SCALE-2))`, then swap `s ∈ S_ramp w` outside `r ∈ coarseWinR N w`!
          have h1 :
              (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_ramp w,
                coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q) ≤
              M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
                ∑ q ∈ coarseWinQ N w, ∑ s ∈ S_ramp w,
                  ∑ r ∈ coarseWinR N w, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q hq => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun r _ => ?_
            have hqF := Finset.mem_filter.mp hq
            have hq_gt : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) := by
              have hlt1 : Real.exp ((w.qLoU : ℝ) / 100000) < (q : ℝ) :=
                lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1
              have hle2 : Real.exp ((zBin * step : ℕ) : ℝ) ≤ Real.exp ((w.qLoU : ℝ) / 100000) := by
                apply Real.exp_le_exp.mpr
                have : (100000 : ℝ) * ((zBin * step : ℕ) : ℝ) ≤ (w.qLoU : ℝ) := by
                  have : 100000 * (zBin * step) ≤ w.qLoU := by rw [← Nat.mul_assoc]; exact hqLoZ
                  exact_mod_cast this
                linarith
              exact lt_of_le_of_lt hle2 hlt1
            have hmq := hS_main_all q hqF.2.1 hqF.2.2 hq_gt
            have hmq_nn := (hS_main_le q hqF.2.1 hqF.2.2 hq_gt).1
            have hw1 := trapezoidWindow_le_one ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) (Real.log (s : ℝ))
            have hkn := logSmoothLinearKernelC_re_nonneg hΔ_pos (((q * r * s : ℕ) : ℝ) / (N : ℝ))
            calc coarseWinWS w s * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
                ≤ 1 * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw1 hkn) hmq_nn
              _ = (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q := by ring
              _ ≤ (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2))) :=
                  mul_le_mul_of_nonneg_left hmq hkn
              _ = M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by ring
          -- Bound each `(q, s)` inner `r`-sum using `sum_ramp_strip_r_le`, killing right ramp if `¬ Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU)`!
          set S_ramp_eff := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then
              (Finset.Ioc (Nat.floor (Real.exp (((w.sLoU - 1000 : ℕ) : ℝ) / 100000)))
                          (Nat.floor (Real.exp ((w.sLoU : ℝ) / 100000)))).filter Nat.Prime ∪
              (Finset.Ioc (Nat.floor (Real.exp ((w.sHiU : ℝ) / 100000)))
                          (Nat.floor (Real.exp (((w.sHiU + 1000 : ℕ) : ℝ) / 100000)))).filter Nat.Prime
            else
              (Finset.Ioc (Nat.floor (Real.exp (((w.sLoU - 1000 : ℕ) : ℝ) / 100000)))
                          (Nat.floor (Real.exp ((w.sLoU : ℝ) / 100000)))).filter Nat.Prime
          have hst_sum_le : (∑ s ∈ S_ramp_eff, (1 : ℝ) / (s : ℝ)) ≤ (stF : ℝ) / (SCALE : ℝ) := by
            dsimp [S_ramp_eff, stF]
            split_ifs
            · refine (sum_union_le_add_p _ _ _ fun _ _ => by positivity).trans ?_
              have hcast : ((st0 + harmonicsHiU w.sHiU (w.sHiU + 1000) : ℤ) : ℝ) / (SCALE : ℝ) =
                  (st0 : ℝ) / (SCALE : ℝ) + (harmonicsHiU w.sHiU (w.sHiU + 1000) : ℝ) / (SCALE : ℝ) := by push_cast; ring
              rw [hcast]; exact add_le_add hst0_harm.2 hst1_harm.2
            · exact hst0_harm.2
          have h2 :
              (∑ q ∈ coarseWinQ N w, ∑ s ∈ S_ramp w, ∑ r ∈ coarseWinR N w,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
              (N : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
                ((qm : ℝ) / (SCALE : ℝ)) * ((stF : ℝ) / (SCALE : ℝ)) := by
            have hR_gt : ∀ r ∈ coarseWinR N w, r.Prime ∧ Real.exp ((yBin * step : ℕ) : ℝ) < (r : ℝ) := fun r hr => by
              have hrF := Finset.mem_filter.mp hr
              refine ⟨hrF.2.1, lt_of_le_of_lt ?_ (lt_of_floor_lt (Finset.mem_Ioc.mp hrF.1).1)⟩
              apply Real.exp_le_exp.mpr
              have : (100000 : ℝ) * ((yBin * step : ℕ) : ℝ) ≤ (w.rLoU : ℝ) := by
                have : 100000 * (yBin * step) ≤ w.rLoU := by rw [← Nat.mul_assoc]; exact hrLoY
                exact_mod_cast this
              linarith
            have hinner_qs : ∀ q ∈ coarseWinQ N w,
                (∑ s ∈ S_ramp w, ∑ r ∈ coarseWinR N w, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
                (N : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) * ((1 : ℝ) / (q : ℝ)) *
                  ((stF : ℝ) / (SCALE : ℝ)) := fun q hq => by
              have hq_pr := (Finset.mem_filter.mp hq).2.1
              have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
              have hq_gtU : (w.qLoU : ℝ) / 100000 < Real.log (q : ℝ) :=
                (Real.lt_log_iff_exp_lt hq_pos).mpr
                  (lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1)
              have hs_bound : ∀ s ∈ S_ramp w,
                  (∑ r ∈ coarseWinR N w, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
                  if s ∈ S_ramp_eff then
                    ((N : ℝ) / ((q : ℝ) * (s : ℝ))) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ)
                  else 0 := fun s hs => by
                have hsF := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
                have hs_not := (Finset.mem_filter.mp hs).2
                have hsI := Finset.mem_Ioc.mp hsF.1
                have hs_pr := hsF.2.1
                have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pr.pos
                have hs_lo_eq : ((w.sLoU - 1000 : ℕ) : ℝ) / 100000 = (w.sLoU : ℝ) / 100000 - 1 / 100 := by
                  rw [Nat.cast_sub (by omega : 1000 ≤ w.sLoU)]; push_cast; ring
                have hs_hi_eq : ((w.sHiU + 1000 : ℕ) : ℝ) / 100000 = (w.sHiU : ℝ) / 100000 + 1 / 100 := by
                  push_cast; ring
                by_cases hsl : Real.log (s : ℝ) ≤ (w.sLoU : ℝ) / 100000
                · have hs_in0 : s ∈ (Finset.Ioc (Nat.floor (Real.exp (((w.sLoU - 1000 : ℕ) : ℝ) / 100000)))
                      (Nat.floor (Real.exp ((w.sLoU : ℝ) / 100000)))).filter Nat.Prime := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hs_pr⟩
                    · rw [hs_lo_eq]; exact hsI.1
                    · exact Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp hsl)
                  have hs_in : s ∈ S_ramp_eff := by
                    dsimp [S_ramp_eff]; split_ifs
                    · exact Finset.mem_union_left _ hs_in0
                    · exact hs_in0
                  simp only [hs_in, ↓reduceIte]
                  exact sum_ramp_strip_r_le hGRH hyS300 hq_pr.pos hs_pr.pos hN hR_gt
                · have hs_gtH : (w.sHiU : ℝ) / 100000 < Real.log (s : ℝ) := by
                    push Not at hsl; by_contra hle; push Not at hle; exact hs_not ⟨hsl, hle⟩
                  by_cases hble : Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) = true
                  · have hs_in1 : s ∈ (Finset.Ioc (Nat.floor (Real.exp ((w.sHiU : ℝ) / 100000)))
                        (Nat.floor (Real.exp (((w.sHiU + 1000 : ℕ) : ℝ) / 100000)))).filter Nat.Prime := by
                      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hs_pr⟩
                      · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp hs_gtH)
                      · rw [hs_hi_eq]; exact hsI.2
                    have hs_in : s ∈ S_ramp_eff := by
                      dsimp [S_ramp_eff]; simp only [hble, ↓reduceIte]; exact Finset.mem_union_right _ hs_in1
                    simp only [hs_in, ↓reduceIte]
                    exact sum_ramp_strip_r_le hGRH hyS300 hq_pr.pos hs_pr.pos hN hR_gt
                  · -- Right ramp is ABOVE `b + Δ`, so EVERY `r ∈ coarseWinR N w` has `q * r * s / N > exp Δ`!
                    have hsum0 : (∑ r ∈ coarseWinR N w, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) = 0 := by
                      refine Finset.sum_eq_zero fun r hr => ?_
                      have hrF := Finset.mem_filter.mp hr
                      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrF.2.1.pos
                      have hr_gtU : (w.rLoU : ℝ) / 100000 < Real.log (r : ℝ) :=
                        (Real.lt_log_iff_exp_lt hr_pos).mpr (lt_of_floor_lt (Finset.mem_Ioc.mp hrF.1).1)
                      have hnot_le : ¬ (w.sHiU + 1 ≤ topBU - w.qLoU - w.rLoU) := fun h => hble (Nat.ble_eq.mpr h)
                      have hsum_top : topBU ≤ w.qLoU + w.rLoU + w.sHiU := by omega
                      have hsum_topR : (topBU : ℝ) ≤ (w.qLoU : ℝ) + (w.rLoU : ℝ) + (w.sHiU : ℝ) := by exact_mod_cast hsum_top
                      have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by
                        push_cast; exact mul_pos (mul_pos hq_pos hr_pos) hs_pos
                      have hlog_gt : Real.log (N : ℝ) + Δ < Real.log (((q * r * s : ℕ) : ℝ)) := by
                        have hmul_log : Real.log (((q * r * s : ℕ) : ℝ)) = Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) := by
                          push_cast; rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne']
                        rw [hmul_log]
                        have htopR : (topBU : ℝ) / 100000 = (b : ℝ) + Δ := by dsimp [topBU, Δ]; push_cast; ring
                        have hsum_div : (topBU : ℝ) / 100000 ≤ (w.qLoU : ℝ) / 100000 + (w.rLoU : ℝ) / 100000 + (w.sHiU : ℝ) / 100000 := by
                          linarith only [hsum_topR]
                        calc Real.log (N : ℝ) + Δ
                            ≤ (b : ℝ) + Δ := add_le_add hlogN_hi le_rfl
                          _ = (topBU : ℝ) / 100000 := htopR.symm
                          _ ≤ (w.qLoU : ℝ) / 100000 + (w.rLoU : ℝ) / 100000 + (w.sHiU : ℝ) / 100000 := hsum_div
                          _ < Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) :=
                              add_lt_add (add_lt_add hq_gtU hr_gtU) hs_gtH
                      have hu_gt : Real.exp Δ < ((q * r * s : ℕ) : ℝ) / (N : ℝ) := by
                        rw [lt_div_iff₀ hNR, ← Real.exp_log hNR, ← Real.exp_add, add_comm]
                        exact (Real.lt_log_iff_exp_lt hqrs_pos).mp hlog_gt
                      exact logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hu_gt
                    rw [hsum0]
                    split_ifs
                    · exact mul_nonneg (mul_nonneg (div_nonneg hNR.le (mul_nonneg hq_pos.le hs_pos.le)) hpm_nn) (Real.exp_pos _).le
                    · exact le_rfl
              calc _ ≤ ∑ s ∈ S_ramp w, if s ∈ S_ramp_eff then
                    ((N : ℝ) / ((q : ℝ) * (s : ℝ))) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) else 0 :=
                  Finset.sum_le_sum hs_bound
                _ = ∑ s ∈ (S_ramp w).filter (fun s => s ∈ S_ramp_eff),
                    ((N : ℝ) / ((q : ℝ) * (s : ℝ))) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
                  rw [← Finset.sum_filter]
                _ ≤ ∑ s ∈ S_ramp_eff,
                    ((N : ℝ) / ((q : ℝ) * (s : ℝ))) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => (Finset.mem_filter.mp hs).2) fun _ _ _ =>
                    mul_nonneg (mul_nonneg (div_nonneg hNR.le (by positivity)) hpm_nn) (Real.exp_pos _).le
                _ = (N : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) * ((1 : ℝ) / (q : ℝ)) *
                    (∑ s ∈ S_ramp_eff, (1 : ℝ) / (s : ℝ)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hst_sum_le
                    (mul_nonneg (mul_nonneg (mul_nonneg hNR.le hpm_nn) (Real.exp_pos _).le) (by positivity))
            calc _ ≤ ∑ q ∈ coarseWinQ N w,
                  (N : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) * ((1 : ℝ) / (q : ℝ)) *
                    ((stF : ℝ) / (SCALE : ℝ)) := Finset.sum_le_sum hinner_qs
              _ = (N : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
                  (∑ q ∈ coarseWinQ N w, (1 : ℝ) / (q : ℝ)) * ((stF : ℝ) / (SCALE : ℝ)) := by
                rw [Finset.mul_sum, Finset.sum_mul]
              _ ≤ _ := by
                have hq_sub_p : coarseWinQ N w ⊆ (Finset.Ioc (Nat.floor (Real.exp ((w.qLoU : ℝ) / 100000)))
                    (Nat.floor (Real.exp ((w.qHiU : ℝ) / 100000)))).filter Nat.Prime := fun q hq => by
                  simp only [coarseWinQ, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
                have hq_le := (Finset.sum_le_sum_of_subset_of_nonneg hq_sub_p fun _ _ _ => by positivity).trans hq_harm.2
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hq_le (mul_nonneg (mul_nonneg hNR.le hpm_nn) (Real.exp_pos _).le))
                  (div_nonneg (by exact_mod_cast hstF_nn) hS.le)
          have hfac_prod :
              (1 / (w.facDen : ℝ)) * (((qm : ℝ) / (SCALE : ℝ)) * ((stF : ℝ) / (SCALE : ℝ))) ≤
              (ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE : ℝ) / (SCALE : ℝ) := by
            have hcd1 := div_le_div_of_nonneg_right (le_ceilDiv_real (qm * stF) hS_posZ) hS.le
            have hrew1 : ((qm * stF : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) = ((qm : ℝ) / (SCALE : ℝ)) * ((stF : ℝ) / (SCALE : ℝ)) := by
              push_cast; ring
            have hcd2 := div_le_div_of_nonneg_right (le_ceilDiv_real (facHi * ceilDiv (qm * stF) SCALE) hS_posZ) hS.le
            have hrew2 : ((facHi * ceilDiv (qm * stF) SCALE : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
                ((facHi : ℝ) / (SCALE : ℝ)) * ((ceilDiv (qm * stF) SCALE : ℝ) / (SCALE : ℝ)) := by push_cast; ring
            have h1' : (1 : ℝ) / (w.facDen : ℝ) ≤ (facHi : ℝ) / (SCALE : ℝ) := by simpa using hfac_mem
            have hmul := mul_le_mul h1' (hrew1.symm.le.trans hcd1)
              (mul_nonneg (div_nonneg (by exact_mod_cast hq_harm.1) hS.le) (div_nonneg (by exact_mod_cast hstF_nn) hS.le))
              (div_nonneg (by exact_mod_cast hfac_nn) hS.le)
            exact hmul.trans (hrew2.symm.le.trans hcd2)
          have hcomb := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hMsw_nn hsp_nn))) (by positivity : (0 : ℝ) ≤ 1 / (w.facDen : ℝ))
          calc _ ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
                ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
                ((1 / (w.facDen : ℝ)) * (((qm : ℝ) / (SCALE : ℝ)) * ((stF : ℝ) / (SCALE : ℝ)))) :=
                hcomb.trans_eq (by ring)
            _ ≤ _ := mul_le_mul_of_nonneg_left hfac_prod (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMsw_nn hsp_nn) hNR.le) hpm_nn) (Real.exp_pos _).le)
        have hih := ih (acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE)
          (fun w' hw' => hsub w' (List.mem_cons_of_mem w hw')) (add_nonneg hacc hstep_nn)
        refine ⟨hih.1, ?_⟩
        simp only [List.map_cons, List.sum_cons]
        set outS := (w :: tl).foldl (fun acc w =>
          let st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
          let stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then
                       st0 + harmonicsHiU w.sHiU (w.sHiU + 1000)
                     else st0
          let qm := harmonicsHiU w.qLoU w.qHiU
          let facHi := (GridI.ofRatParts 1 w.facDen).hi
          acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) acc
        have hcast : ((outS - acc : ℤ) : ℝ) / (SCALE : ℝ) =
            ((ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE : ℤ) : ℝ) / (SCALE : ℝ) +
            ((outS - (acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) : ℤ) : ℝ) / (SCALE : ℝ) := by push_cast; ring
        have h2 : (tl.map winRamp).sum ≤
            M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
              ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
              (((outS - (acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) : ℤ) : ℝ) / (SCALE : ℝ)) := hih.2
        change winRamp w + (tl.map winRamp).sum ≤
            M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
              ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) *
              (((outS - acc : ℤ) : ℝ) / (SCALE : ℝ))
        rw [hcast, mul_add]
        linarith only [hwin_r, h2]
    obtain ⟨hstr_nn, hstr_bd⟩ := hfold_ramp wins 0 (fun _ h => h) le_rfl
    simp only [sub_zero] at hstr_bd
    have hlogN_mul : Real.log (N : ℝ) * (N : ℝ) ≤ modeVolumeX .linear (N : ℝ) * (b2Z : ℝ) := by
      unfold modeVolumeX modeNormConst
      have hb2R : (b2Z : ℝ) = 2 * (b : ℝ) := by dsimp [b2Z]; push_cast; ring
      rw [hb2R]; nlinarith
    have hstr10_bd : ((stripsS : ℝ) / (SCALE : ℝ)) * (b2Z : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) ≤
        (strips10 : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (stripsS * b2Z * pMomCeil10 (yBin * step)) hS_posZ) hS.le
      have hrew : ((stripsS * b2Z * pMomCeil10 (yBin * step) : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
          ((stripsS : ℝ) / (SCALE : ℝ)) * (b2Z : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) := by push_cast; ring
      exact hrew.symm.le.trans hcd
    have hpm_nn : 0 ≤ (pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ) :=
      (by positivity : (0 : ℝ) ≤ 1 / (2 * ((yBin * step : ℕ) : ℝ))).trans (pMomCeil10_ge_inv_two _ (by omega))
    have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
    calc Real.log (N : ℝ) * (wins.map winRamp).sum
        ≤ Real.log (N : ℝ) * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (N : ℝ) *
            ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) * ((stripsS : ℝ) / (SCALE : ℝ))) :=
          mul_le_mul_of_nonneg_left hstr_bd hlogN_nn
      _ = M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (Real.log (N : ℝ) * (N : ℝ)) *
          (((stripsS : ℝ) / (SCALE : ℝ)) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ))) * Real.exp (2 * Δ) := by ring
      _ ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (modeVolumeX .linear (N : ℝ) * (b2Z : ℝ)) *
          (((stripsS : ℝ) / (SCALE : ℝ)) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ))) * Real.exp (2 * Δ) := by
          have : 0 ≤ ((stripsS : ℝ) / (SCALE : ℝ)) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ)) :=
            mul_nonneg (div_nonneg (by exact_mod_cast hstr_nn) hS.le) hpm_nn
          gcongr
      _ = M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) *
          (((stripsS : ℝ) / (SCALE : ℝ)) * (b2Z : ℝ) * ((pMomCeil10 (yBin * step) : ℝ) / (SCALE : ℝ))) * Real.exp (2 * Δ) := by ring
      _ ≤ _ := by
          have : 0 ≤ modeVolumeX .linear (N : ℝ) := by unfold modeVolumeX modeNormConst; positivity
          gcongr
  -- Piece B: Bound `Real.log N * (wins.map winRep).sum` by `M_sw * (SCALE/(SCALE-2)) * modeVolumeX .linear N * (1 / (2 * SCALE))`!
  have hRep_bd :
      Real.log (N : ℝ) * (wins.map winRep).sum ≤
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) := by
    have hwin_rep : ∀ w ∈ wins, winRep w ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (24 / (20 : ℝ) ^ 20)) := by
      intro w hw
      obtain ⟨hfd, hqLoZ, hrLoY, _, _, _, _, _, _, _, _, _, _, hsLo30, _, _⟩ := hw_props.2 w hw
      have hfac1 : (1 : ℝ) / (w.facDen : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hfd)).mpr (by exact_mod_cast hfd)
      have hQ300 : ∀ q ∈ coarseWinQ N w, Real.exp 300 < (q : ℝ) := fun q hq => by
        have hlt1 := lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlt1
        have h1 : 30000000 ≤ w.qLoU := by rw [Nat.mul_assoc] at hqLoZ; omega
        have : (30000000 : ℝ) ≤ (w.qLoU : ℝ) := by exact_mod_cast h1
        linarith
      have hR300 : ∀ r ∈ coarseWinR N w, Real.exp 300 < (r : ℝ) := fun r hr => by
        have hlt1 := lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlt1
        have hy300 : 300 ≤ yBin * step := le_trans hZ300 (Nat.mul_le_mul_right step (by omega))
        have h1 : 30000000 ≤ w.rLoU := by rw [Nat.mul_assoc] at hrLoY; omega
        have : (30000000 : ℝ) ≤ (w.rLoU : ℝ) := by exact_mod_cast h1
        linarith
      have hS300 : ∀ s ∈ S_int w, Real.exp 300 < (s : ℝ) := fun s hs => by
        have hs' := (Finset.mem_filter.mp hs).2
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1.pos
        have h1s : 30000000 ≤ w.sLoU := by omega
        have h1 : (300 : ℝ) ≤ (w.sLoU : ℝ) / 100000 := by
          have : (30000000 : ℝ) ≤ (w.sLoU : ℝ) := by exact_mod_cast h1s
          linarith
        exact (Real.lt_log_iff_exp_lt hs_pos).mp (lt_of_le_of_lt h1 hs'.1)
      have hdiag := repeated_primes_window_le hN hQ300 hR300 hS300
      dsimp [winRep]
      have hpull :
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_int w,
            if (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
          M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
            (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ S_int w,
              if (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · have hqF := Finset.mem_filter.mp hq
          have hq_gt : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) := by
            have hlt1 := lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1
            refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlt1
            have h1 : 100000 * (zBin * step) ≤ w.qLoU := by rw [← Nat.mul_assoc]; exact hqLoZ
            have : (100000 : ℝ) * ((zBin * step : ℕ) : ℝ) ≤ (w.qLoU : ℝ) := by exact_mod_cast h1
            linarith
          have hmq := hS_main_all q hqF.2.1 hqF.2.2 hq_gt
          have hkn := logSmoothLinearKernelC_re_nonneg hΔ_pos (((q * r * s : ℕ) : ℝ) / (N : ℝ))
          calc _ ≤ (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2))) :=
                mul_le_mul_of_nonneg_left hmq hkn
            _ = _ := by ring
        · simp
      have h1 : (1 / (w.facDen : ℝ)) * _ ≤ 1 * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (24 / (20 : ℝ) ^ 20))) :=
        mul_le_mul hfac1 (hpull.trans (mul_le_mul_of_nonneg_left hdiag (mul_nonneg hMsw_nn (div_nonneg hS.le (by unfold SCALE; norm_num)))))
          (Finset.sum_nonneg fun q hq => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
            split_ifs
            · have hqF := Finset.mem_filter.mp hq
              have hq_gt : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) := by
                have hlt1 := lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1
                refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlt1
                have h1 : 100000 * (zBin * step) ≤ w.qLoU := by rw [← Nat.mul_assoc]; exact hqLoZ
                have : (100000 : ℝ) * ((zBin * step : ℕ) : ℝ) ≤ (w.qLoU : ℝ) := by exact_mod_cast h1
                linarith
              exact mul_nonneg (logSmoothLinearKernelC_re_nonneg hΔ_pos _) (hS_main_le q hqF.2.1 hqF.2.2 hq_gt).1
            · exact le_rfl)
          zero_le_one
      simpa only [one_mul] using h1
    have hsum_rep : (wins.map winRep).sum ≤ 8 * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (24 / (20 : ℝ) ^ 20))) := by
      have hlen : (wins.length : ℝ) ≤ 8 := by exact_mod_cast hw_props.1
      have hle_const : ∀ (ws : List CoarseWindowU) (C : ℝ), (∀ w ∈ ws, winRep w ≤ C) → (ws.map winRep).sum ≤ (ws.length : ℝ) * C := by
        intro ws C hC; induction ws with
        | nil => simp
        | cons w tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hC w (List.mem_cons_self ..), ih fun w' hw' => hC w' (List.mem_cons_of_mem w hw')]
      exact (hle_const wins _ hwin_rep).trans (mul_le_mul_of_nonneg_right hlen (by
        have : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num); positivity))
    have hnum : (b : ℝ) * 2 * (8 * (24 / (20 : ℝ) ^ 20)) ≤ 1 / (2 * (SCALE : ℝ)) := by
      have hbR : (b : ℝ) ≤ 57600 := by exact_mod_cast hb57600
      unfold SCALE; nlinarith
    have hlogN_mul : Real.log (N : ℝ) * (N : ℝ) ≤ modeVolumeX .linear (N : ℝ) * (2 * (b : ℝ)) := by
      unfold modeVolumeX modeNormConst; nlinarith
    have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
    calc Real.log (N : ℝ) * (wins.map winRep).sum
        ≤ Real.log (N : ℝ) * (8 * (M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (24 / (20 : ℝ) ^ 20)))) :=
          mul_le_mul_of_nonneg_left hsum_rep hlogN_nn
      _ = M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (Real.log (N : ℝ) * (N : ℝ)) * (8 * (24 / (20 : ℝ) ^ 20)) := by ring
      _ ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (modeVolumeX .linear (N : ℝ) * (2 * (b : ℝ))) * (8 * (24 / (20 : ℝ) ^ 20)) := by gcongr
      _ = M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * ((b : ℝ) * 2 * (8 * (24 / (20 : ℝ) ^ 20))) := by ring
      _ ≤ _ := by
          have : 0 ≤ modeVolumeX .linear (N : ℝ) := by unfold modeVolumeX modeNormConst; positivity
          gcongr
  -- Piece C: Bound `(wins.map winIntDist).sum` by ordered `(oneMed, zeroMed)` 4-bin super-cell sums!
  have hz4_eq : z4 * h4 = zBin * step := by
    dsimp [z4, h4]; rw [← Nat.mul_assoc, show zBin / 4 * 4 = zBin by omega]
  have hy4_eq : y4 * h4 = yBin * step := by
    dsimp [y4, h4]; rw [← Nat.mul_assoc, show yBin / 4 * 4 = yBin by omega]
  have hc4_eq : c4 * h4 = cutoff * step := by
    dsimp [c4, h4]; rw [← Nat.mul_assoc, show cutoff / 4 * 4 = cutoff by omega]
  set M_N := Nat.floor ((N : ℝ) * Real.exp Δ)
  let cellTriples : ℕ → ℕ → ℝ := fun j4 k4 =>
    ∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
      ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
        ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
          (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
  have hcellT_nn : ∀ j4 k4, 0 ≤ cellTriples j4 k4 := fun j4 k4 =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
  -- Helper: any triple `(q, r, s)` of primes with `q < r < s`, `q > Z`, `r > Y`, `q*r*s ≤ N * exp Δ`
  -- lies in a unique `(j4, k4)` with `z4 + 1 ≤ j4 ≤ maxJ4` and `max (y4 + 1) j4 ≤ k4 ≤ lastR4`!
  have hIntDist_le_cells :
      (wins.map winIntDist).sum ≤
        M_sw * (
          (1 / 2 : ℝ) * ∑ j4 ∈ Finset.Icc (z4 + 1) y4,
            (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
              ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4 +
          ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4,
            ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4) := by
    -- Helper: cover any ordered prime sum `q ∈ (Ioc ⌊exp(lo1)⌋ ⌊exp(hi1)⌋)` by `binPrimes ((j4-1)*h4) (j4*h4)`!
    have hbin_union : ∀ (loB hiB : ℕ), loB ≤ hiB → 1 ≤ loB * h4 →
        (Finset.Ioc (Nat.floor (Real.exp ((loB * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((hiB * h4 : ℕ) : ℝ)))).filter Nat.Prime =
        (Finset.Icc (loB + 1) hiB).biUnion (fun j => binPrimes ((j - 1) * h4) (j * h4)) := by
      intro loB hiB hle hlo1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Icc, binPrimes]
      constructor
      · rintro ⟨⟨h1, h2⟩, hpr⟩
        have hp3 : 3 ≤ p := by
          have hgt : Real.exp ((loB * h4 : ℕ) : ℝ) < (p : ℝ) := lt_of_floor_lt h1
          have h2e : (2 : ℝ) ≤ Real.exp ((loB * h4 : ℕ) : ℝ) :=
            le_trans (by norm_num : (2 : ℝ) ≤ 1 + 1)
              ((Real.add_one_le_exp (1 : ℝ)).trans (Real.exp_le_exp.mpr (by exact_mod_cast hlo1)))
          have h2p : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt h2e hgt
          have : 2 < p := by exact_mod_cast h2p
          omega
        -- Find the minimal `j` with `p ≤ ⌊exp(j * h4)⌋`!
        have hex : ∃ j, p ≤ Nat.floor (Real.exp ((j * h4 : ℕ) : ℝ)) := ⟨hiB, h2⟩
        set j := Nat.find hex
        have hj_spec : p ≤ Nat.floor (Real.exp ((j * h4 : ℕ) : ℝ)) := Nat.find_spec hex
        have hj_le : j ≤ hiB := Nat.find_min' hex h2
        have hj_gt_lo : loB < j := by
          by_contra hle'
          have hfl : Nat.floor (Real.exp ((j * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((loB * h4 : ℕ) : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
          omega
        have hjm1 : Nat.floor (Real.exp (((j - 1) * h4 : ℕ) : ℝ)) < p := by
          have := Nat.find_min hex (show j - 1 < j by omega)
          omega
        exact ⟨j, ⟨by omega, hj_le⟩, ⟨hjm1, hj_spec⟩, hpr, hp3⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, ⟨h1, h2⟩, hpr⟩
        have hfl1 : Nat.floor (Real.exp ((loB * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j - 1) * h4 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
        have hfl2 : Nat.floor (Real.exp ((j * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((hiB * h4 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 hj2))
        exact ⟨⟨by omega, by omega⟩, hpr.1⟩
    have hbin_disj : ∀ (S : Finset ℕ), (S : Set ℕ).PairwiseDisjoint (fun j => binPrimes ((j - 1) * h4) (j * h4)) := by
      intro S j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfl : Nat.floor (Real.exp ((j1 * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j2 - 1) * h4 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
        omega
      · have hfl : Nat.floor (Real.exp ((j2 * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j1 - 1) * h4 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
        omega
    -- Step C1: Bound the 6 `med` windows by `(1/2) * ∑_{j4 ∈ [z4+1, y4]} sp(j4) * ∑_{k4 ∈ [y4+1, lastR4]} cellTriples j4 k4`!
    set zU := 100000 * zBin * step
    set yU := 100000 * yBin * step
    set bU := 100000 * b + 100
    set lastQU := if Nat.ble yU (bU - 2 * yU) then yU else bU - 2 * yU
    set span100 := (lastQU - zU) / 100
    set brk1 := zU + 54 * span100
    set brk2 := zU + 80 * span100
    have hmed_pair : ∀ (lU rU : ℕ), zU ≤ lU → rU ≤ yU →
        let smallU := (bU - lU) / 2
        let largeU := bU - lU - yU
        let w4 : CoarseWindowU := ⟨4, lU, rU, yU, smallU, yU, smallU⟩
        let w2 : CoarseWindowU := ⟨2, lU, rU, yU, smallU, smallU, largeU⟩
        winIntDist w4 + winIntDist w2 ≤
          (1 / 2 : ℝ) * ∑ q ∈ coarseWinQ N w4,
            S_sw.mainNotDvd q *
              ∑ r ∈ (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime,
                ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                  (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
      intro lU rU hlU hrU smallU largeU w4 w2
      have hQ_eq : coarseWinQ N w2 = coarseWinQ N w4 := rfl
      have hR_eq : coarseWinR N w2 = coarseWinR N w4 := rfl
      have hS4_eq : S_int w4 = coarseWinR N w4 := by
        ext s; simp only [S_int, coarseWinS, coarseWinR, w4, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hpr, hnd⟩, hlo_s, hhi_s⟩
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
          exact ⟨⟨Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp hlo_s),
            Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp hhi_s)⟩, hpr, hnd⟩
        · rintro ⟨⟨h1, h2⟩, hpr, hnd⟩
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hlo_s : (yU : ℝ) / 100000 < Real.log (s : ℝ) := (Real.lt_log_iff_exp_lt hs_pos).mpr (lt_of_floor_lt h1)
          have hhi_s : Real.log (s : ℝ) ≤ (smallU : ℝ) / 100000 := (Real.log_le_iff_le_exp hs_pos).mpr ((Nat.cast_le.mpr h2).trans (Nat.floor_le (Real.exp_pos _).le))
          exact ⟨⟨⟨Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp (by linarith)),
            Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp (by linarith))⟩, hpr, hnd⟩, hlo_s, hhi_s⟩
      -- Any `r ∈ coarseWinR N w4` with a nonzero `s > r` term satisfies `r ≤ ⌊exp(lastR4 * h4)⌋`!
      have hr_le_lastR : ∀ q ∈ coarseWinQ N w4, ∀ r ∈ coarseWinR N w4, ∀ s : ℕ,
          r < s → (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re ≠ 0 →
          r ∈ (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime := by
        intro q hq r hr s hrs hne0
        have hqF := Finset.mem_filter.mp hq
        have hrF := Finset.mem_filter.mp hr
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqF.2.1.pos
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrF.2.1.pos
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_exp : ((q * r * s : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp Δ := by
          by_contra hgt; push Not at hgt; exact hne0 (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hgt)
        have hq_gt : ((z4 * h4 : ℕ) : ℝ) < Real.log (q : ℝ) := by
          rw [hz4_eq]
          have h1 := (Real.lt_log_iff_exp_lt hq_pos).mpr (lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1)
          have h2 : ((zBin * step : ℕ) : ℝ) ≤ (lU : ℝ) / 100000 := by
            have h2' : 100000 * (zBin * step) ≤ lU := by dsimp [zU] at hlU; rw [Nat.mul_assoc] at hlU; exact hlU
            have : (100000 : ℝ) * ((zBin * step : ℕ) : ℝ) ≤ (lU : ℝ) := by exact_mod_cast h2'
            linarith
          linarith
        have hlog_sum : Real.log (q : ℝ) + 2 * Real.log (r : ℝ) < (b : ℝ) + Δ := by
          have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by
            push_cast; exact mul_pos (mul_pos hq_pos hr_pos) hs_pos
          have h1 := Real.log_le_log hqrs_pos ((div_le_iff₀ hNR).mp hle_exp)
          push_cast at h1
          rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne',
            Real.log_mul (Real.exp_pos _).ne' hNR.ne', Real.log_exp] at h1
          have hlr_s : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
          linarith
        have hlogr_le : Real.log (r : ℝ) ≤ ((lastR4 * h4 : ℕ) : ℝ) := by
          have h2r : 2 * Real.log (r : ℝ) < (b : ℝ) - ((z4 * h4 : ℕ) : ℝ) + Δ := by linarith
          have h2l : (b : ℝ) - ((z4 * h4 : ℕ) : ℝ) + Δ ≤ 2 * ((lastR4 * h4 : ℕ) : ℝ) := by
            have hnat : b + 1 ≤ z4 * h4 + 2 * (lastR4 * h4) := by
              dsimp [lastR4]; have hh4_pos : 0 < h4 := by dsimp [h4]; omega
              have hdm := Nat.div_add_mod b h4; rw [Nat.mul_comm] at hdm
              have hmod := Nat.mod_lt b hh4_pos
              have h3 : b / h4 + 1 ≤ z4 + 2 * ((b / h4 - z4) / 2 + 1) := by omega
              have h4m := Nat.mul_le_mul_right h4 h3
              rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at h4m
              omega
            have hnatR : (b : ℝ) + 1 ≤ ((z4 * h4 : ℕ) : ℝ) + 2 * ((lastR4 * h4 : ℕ) : ℝ) := by exact_mod_cast hnat
            dsimp [Δ]; linarith
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hrF.2.1⟩
        · have hyU_eq : (yU : ℝ) / 100000 = ((y4 * h4 : ℕ) : ℝ) := by rw [hy4_eq]; dsimp [yU]; push_cast; ring
          simpa [w4, hyU_eq] using (Finset.mem_Ioc.mp hrF.1).1
        · exact Nat.le_floor ((Real.log_le_iff_le_exp hr_pos).mp hlogr_le)
      -- Combine `winIntDist w4` (factor `1/4`, symmetric `r < s` and `s < r`) + `winIntDist w2` (factor `1/2`, `r < s`)!
      dsimp [winIntDist]
      rw [hQ_eq, hR_eq, hS4_eq]
      have hf4 : (1 : ℝ) / ((w4.facDen : ℕ) : ℝ) = 1 / 4 := by dsimp [w4]
      have hf2 : (1 : ℝ) / ((w2.facDen : ℕ) : ℝ) = 1 / 2 := by dsimp [w2]
      rw [hf4, hf2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqF := Finset.mem_filter.mp hq
      have hq_gt : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) := by
        have hlt1 := lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1
        refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hlt1
        have h2' : 100000 * (zBin * step) ≤ lU := by dsimp [zU] at hlU; rw [Nat.mul_assoc] at hlU; exact hlU
        have : (100000 : ℝ) * ((zBin * step : ℕ) : ℝ) ≤ (lU : ℝ) := by exact_mod_cast h2'
        linarith
      have hmq_nn := (hS_main_le q hqF.2.1 hqF.2.2 hq_gt).1
      -- Inside `w4`: `r, s ∈ coarseWinR N w4`, distinct implies `r ≠ s`, symmetric in `(r, s)` -> `2 * ∑_{r < s}`!
      have hw4_sym :
          (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
            if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
          2 * S_sw.mainNotDvd q * ∑ r ∈ coarseWinR N w4, ∑ s ∈ (coarseWinR N w4).filter (fun s => r < s),
            (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        have hsplit_rs :
            (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
            (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if r < s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) +
            (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if s < r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          have hnn := mul_nonneg (logSmoothLinearKernelC_re_nonneg hΔ_pos (((q * r * s : ℕ) : ℝ) / (N : ℝ))) hmq_nn
          by_cases h1 : r < s
          · have h2 : ¬ s < r := by omega
            split_ifs <;> linarith
          · by_cases h2 : s < r
            · split_ifs <;> linarith
            · have heq : r = s := by omega
              simp [heq]
        have hswap :
            (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if s < r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) =
            ∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if r < s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          have hm : q * s * r = q * r * s := by ring
          rw [hm]
        have hpull :
            (∑ r ∈ coarseWinR N w4, ∑ s ∈ coarseWinR N w4,
              if r < s then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) =
            S_sw.mainNotDvd q * ∑ r ∈ coarseWinR N w4, ∑ s ∈ (coarseWinR N w4).filter (fun s => r < s),
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        linarith
      -- Inside `w2`: `r ∈ coarseWinR N w4` and `s ∈ S_int w2` (`log r ≤ smallU/10^5 < log s`), so `r < s` automatically!
      have hw2_le :
          (∑ r ∈ coarseWinR N w4, ∑ s ∈ S_int w2,
            if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
          S_sw.mainNotDvd q * ∑ r ∈ coarseWinR N w4, ∑ s ∈ (S_int w2).filter (fun s => r < s),
            (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
        conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun s hs => ?_
        have hr_le_sm : (r : ℝ) ≤ Real.exp ((smallU : ℝ) / 100000) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (Real.exp_pos _).le)
        have hs_gt_sm : Real.exp ((smallU : ℝ) / 100000) < (s : ℝ) :=
          (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1.pos)).mp (Finset.mem_filter.mp hs).2.1
        have hrs : r < s := by exact_mod_cast lt_of_le_of_lt hr_le_sm hs_gt_sm
        simp only [hrs, ↓reduceIte]
        by_cases hdis : q = r ∨ r = s ∨ q = s
        · simp only [hdis, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg hmq_nn (logSmoothLinearKernelC_re_nonneg hΔ_pos _)
        · simp only [hdis, not_false_eq_true, ↓reduceIte]
          exact le_of_eq (by ring)
      -- Combine `(coarseWinR N w4).filter (r < ·)` and `(S_int w2).filter (r < ·)` (DISJOINT!) into `(Ioc r ⌊U₀ * exp Δ⌋).filter Prime`!
      have hcomb_s :
          (∑ r ∈ coarseWinR N w4, ∑ s ∈ (coarseWinR N w4).filter (fun s => r < s),
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
          (∑ r ∈ coarseWinR N w4, ∑ s ∈ (S_int w2).filter (fun s => r < s),
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
          ∑ r ∈ (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime,
            ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
              (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        rw [← Finset.sum_add_distrib]
        set R_big := (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime
        have hstep_r : ∀ r ∈ coarseWinR N w4,
            (∑ s ∈ (coarseWinR N w4).filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
            (∑ s ∈ (S_int w2).filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
            if r ∈ R_big then
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
            else 0 := fun r hr => by
          have hdisj : Disjoint ((coarseWinR N w4).filter (fun s => r < s)) ((S_int w2).filter (fun s => r < s)) := by
            rw [Finset.disjoint_left]; intro s h1 h2
            have hs1 : (s : ℝ) ≤ Real.exp ((smallU : ℝ) / 100000) :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2).trans (Nat.floor_le (Real.exp_pos _).le)
            have hs2 : Real.exp ((smallU : ℝ) / 100000) < (s : ℝ) :=
              (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2.1.pos)).mp
                (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            linarith
          rw [← Finset.sum_union hdisj]
          set U_s := ((coarseWinR N w4).filter (fun s => r < s)) ∪ ((S_int w2).filter (fun s => r < s))
          by_cases hr_in : r ∈ R_big
          · simp only [hr_in, ↓reduceIte]
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqF.2.1.pos
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.1.pos
            set M_s := Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ)
            have hfilt_s : (∑ s ∈ U_s, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) =
                ∑ s ∈ U_s.filter (fun s => s ≤ M_s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
              split_ifs with hle; rfl
              symm
              have hgt : (N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ < (s : ℝ) :=
                lt_of_floor_lt (x := (N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ) (by omega : M_s < s)
              have hu : Real.exp Δ < ((q * r * s : ℕ) : ℝ) / (N : ℝ) := by
                rw [div_mul_eq_mul_div] at hgt
                rw [lt_div_iff₀ hNR]; push_cast
                have := (div_lt_iff₀ (mul_pos hq_pos hr_pos)).mp hgt
                nlinarith
              exact (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hu).symm
            rw [hfilt_s]
            have hsub_s : U_s.filter (fun s => s ≤ M_s) ⊆ (Finset.Ioc r M_s).filter Nat.Prime := fun s hs => by
              have h1 := (Finset.mem_filter.mp hs).1
              have hle := (Finset.mem_filter.mp hs).2
              rcases Finset.mem_union.mp h1 with ha | hb
              · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp ha).2, hle⟩,
                  (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hb).2, hle⟩,
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2.1⟩
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
          · simp only [hr_in, ↓reduceIte]
            have h0 : ∑ s ∈ U_s, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              have hrs : r < s := by
                rcases Finset.mem_union.mp hs with ha | hb <;> exact (Finset.mem_filter.mp ‹_›).2
              by_contra hne0
              exact hr_in (hr_le_lastR q hq r hr s hrs hne0)
            rw [h0]
        refine (Finset.sum_le_sum hstep_r).trans ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => (Finset.mem_filter.mp hr).2)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
      have hmul_comb := mul_le_mul_of_nonneg_left hcomb_s hmq_nn
      linarith only [hw4_sym, hw2_le, hmul_comb]
    -- Step C2: Bound the 2 `zeroMed` windows (when `3 * yU + 1 ≤ bU`) by `M_sw * ∑_{j4 ∈ [y4+1, maxJ4]} ∑_{k4 ∈ [j4, lastR4]} cellTriples j4 k4`!
    have hzero_pair : Nat.ble (3 * yU + 1) bU = true →
        let short0U := (bU - yU) / 2
        let long0U := bU - 2 * yU
        let w6 : CoarseWindowU := ⟨6, yU, short0U, yU, short0U, yU, short0U⟩
        let w2 : CoarseWindowU := ⟨2, yU, short0U, yU, short0U, short0U, long0U⟩
        winIntDist w6 + winIntDist w2 ≤
          M_sw * ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4 := by
      intro h3y short0U long0U w6 w2
      have hS6_eq : S_int w6 = coarseWinQ N w6 := by
        ext s; simp only [S_int, coarseWinS, coarseWinQ, w6, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hpr, hnd⟩, hlo_s, hhi_s⟩
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
          exact ⟨⟨Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp hlo_s),
            Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp hhi_s)⟩, hpr, hnd⟩
        · rintro ⟨⟨h1, h2⟩, hpr, hnd⟩
          have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hlo_s : (yU : ℝ) / 100000 < Real.log (s : ℝ) := (Real.lt_log_iff_exp_lt hs_pos).mpr (lt_of_floor_lt h1)
          have hhi_s : Real.log (s : ℝ) ≤ (short0U : ℝ) / 100000 := (Real.log_le_iff_le_exp hs_pos).mpr ((Nat.cast_le.mpr h2).trans (Nat.floor_le (Real.exp_pos _).le))
          exact ⟨⟨⟨Nat.floor_lt (Real.exp_pos _).le |>.mpr ((Real.lt_log_iff_exp_lt hs_pos).mp (by linarith)),
            Nat.le_floor ((Real.log_le_iff_le_exp hs_pos).mp (by linarith))⟩, hpr, hnd⟩, hlo_s, hhi_s⟩
      -- For every `q ∈ coarseWinQ N w6`, `q > Y > Zc`, so `S_sw.mainNotDvd q ≤ M_sw`!
      have hmq_Msw : ∀ q ∈ coarseWinQ N w6, S_sw.mainNotDvd q ≤ M_sw := fun q hq => by
        have hqF := Finset.mem_filter.mp hq
        have hq_gtY : Real.exp ((yBin * step : ℕ) : ℝ) < (q : ℝ) := by
          have h1 := lt_of_floor_lt (Finset.mem_Ioc.mp hqF.1).1
          have hyU_eq : (yU : ℝ) / 100000 = ((yBin * step : ℕ) : ℝ) := by dsimp [yU]; push_cast; ring
          simpa [w6, hyU_eq] using h1
        have hq_gtZ : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right step (by omega))) hq_gtY
        have hq_gtZc : Zc < (q : ℝ) :=
          lt_of_le_of_lt (Real.exp_le_exp.mpr (by exact_mod_cast (by omega : cutoff * step ≤ yBin * step))) hq_gtY
        have h := (hS_main_le q hqF.2.1 hqF.2.2 hq_gtZ).2
        simpa [not_le.mpr hq_gtZc] using h
      set A := coarseWinQ N w6
      set B := S_int w2
      have hQ2 : coarseWinQ N w2 = A := rfl
      have hR6 : coarseWinR N w6 = A := rfl
      have hR2 : coarseWinR N w2 = A := rfl
      -- By 6-fold symmetry of `A × A × A`, `winIntDist w6 ≤ M_sw * ∑_{q < r < s ∈ A} kernel(q*r*s/N)`!
      have hw6_bd : winIntDist w6 ≤
          M_sw * ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s),
            (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        dsimp [winIntDist]
        rw [hR6, hS6_eq]
        have hf6 : (1 : ℝ) / ((w6.facDen : ℕ) : ℝ) = 1 / 6 := by dsimp [w6]
        rw [hf6]
        have hdrop_M :
            (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
            M_sw * ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
          by_cases hne : ¬ (q = r ∨ r = s ∨ q = s)
          · simp only [hne]
            calc (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
                ≤ (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * M_sw :=
                  mul_le_mul_of_nonneg_left (hmq_Msw q hq) (logSmoothLinearKernelC_re_nonneg hΔ_pos _)
              _ = M_sw * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by ring
          · simp [hne]
        -- Partition pairwise-distinct `(q, r, s) ∈ A^3` into the 6 permutations of `p₁ < p₂ < p₃`!
        let f3 : ℕ → ℕ → ℕ → ℝ := fun a b c => (logSmoothLinearKernelC Δ (((a * b * c : ℕ) : ℝ) / (N : ℝ))).re
        have hperm6 :
            (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if ¬ (q = r ∨ r = s ∨ q = s) then f3 q r s else 0) =
            6 * ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s), f3 q r s := by
          have hord_eq : ∀ q r s : ℕ, (q = r ∨ r = s ∨ q = s) →
              (if ¬ (q = r ∨ r = s ∨ q = s) then f3 q r s else 0) =
              (if q < r ∧ r < s then f3 q r s else 0) + (if q < s ∧ s < r then f3 q r s else 0) +
              (if r < q ∧ q < s then f3 q r s else 0) + (if r < s ∧ s < q then f3 q r s else 0) +
              (if s < q ∧ q < r then f3 q r s else 0) + (if s < r ∧ r < q then f3 q r s else 0) := fun q r s heq => by
            split_ifs <;> first | omega | ring
          have hord' : ∀ q r s : ℕ,
              (if ¬ (q = r ∨ r = s ∨ q = s) then f3 q r s else 0) =
              (if q < r ∧ r < s then f3 q r s else 0) + (if q < s ∧ s < r then f3 q r s else 0) +
              (if r < q ∧ q < s then f3 q r s else 0) + (if r < s ∧ s < q then f3 q r s else 0) +
              (if s < q ∧ q < r then f3 q r s else 0) + (if s < r ∧ r < q then f3 q r s else 0) := fun q r s => by
            rcases lt_trichotomy q r with hqr | rfl | hrq
            · rcases lt_trichotomy r s with hrs | rfl | hsr
              · have hqs : q < s := lt_trans hqr hrs
                simp [hqr, hrs, hqs, hqr.ne, hrs.ne, hqs.ne, not_lt.mpr hqr.le, not_lt.mpr hrs.le, not_lt.mpr hqs.le]
              · exact hord_eq _ _ _ (by omega)
              · rcases lt_trichotomy q s with hqs | rfl | hsq
                · simp [hqr, hsr, hqs, hqr.ne, hsr.ne', hqs.ne, not_lt.mpr hqr.le, not_lt.mpr hsr.le, not_lt.mpr hqs.le]
                · exact hord_eq _ _ _ (by omega)
                · simp [hqr, hsr, hsq, hqr.ne, hsr.ne', hsq.ne', not_lt.mpr hqr.le, not_lt.mpr hsr.le, not_lt.mpr hsq.le]
            · exact hord_eq _ _ _ (by omega)
            · rcases lt_trichotomy q s with hqs | rfl | hsq
              · have hrs : r < s := lt_trans hrq hqs
                simp [hrq, hqs, hrs, hrq.ne', hqs.ne, hrs.ne, not_lt.mpr hrq.le, not_lt.mpr hqs.le, not_lt.mpr hrs.le]
              · exact hord_eq _ _ _ (by omega)
              · rcases lt_trichotomy r s with hrs | rfl | hsr
                · simp [hrq, hsq, hrs, hrq.ne', hsq.ne', hrs.ne, not_lt.mpr hrq.le, not_lt.mpr hsq.le, not_lt.mpr hrs.le]
                · exact hord_eq _ _ _ (by omega)
                · simp [hrq, hsq, hsr, hrq.ne', hsq.ne', hsr.ne', not_lt.mpr hrq.le, not_lt.mpr hsq.le, not_lt.mpr hsr.le]
          simp_rw [hord', Finset.sum_add_distrib]
          set T := ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s), f3 q r s
          have hT_eq : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if q < r ∧ r < s then f3 q r s else 0) = T := by
            dsimp [T]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hqr : q < r
            · simp [hqr, Finset.sum_filter]
            · simp [hqr]
          have hT2 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if q < s ∧ s < r then f3 q r s else 0) = T := by
            rw [← hT_eq]; refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              dsimp [f3]; rw [show q * s * r = q * r * s by ring]
          have hT3 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if r < q ∧ q < s then f3 q r s else 0) = T := by
            rw [← hT_eq, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              dsimp [f3]; rw [show r * q * s = q * r * s by ring]
          have hT4 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if r < s ∧ s < q then f3 q r s else 0) = T := by
            rw [← hT2, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              dsimp [f3]; rw [show r * q * s = q * r * s by ring]
          have hT5 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if s < q ∧ q < r then f3 q r s else 0) = T := by
            have h1 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if s < q ∧ q < r then f3 q r s else 0) =
                ∑ q ∈ A, ∑ s ∈ A, ∑ r ∈ A, if s < q ∧ q < r then f3 q r s else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [h1, Finset.sum_comm, ← hT_eq]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
              dsimp [f3]; rw [show q * r * s = s * q * r by ring]
          have hT6 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if s < r ∧ r < q then f3 q r s else 0) = T := by
            have h1 : (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ A, if s < r ∧ r < q then f3 q r s else 0) =
                ∑ q ∈ A, ∑ s ∈ A, ∑ r ∈ A, if s < r ∧ r < q then f3 q r s else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [h1, Finset.sum_comm, ← hT2]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by
              dsimp [f3]; rw [show q * r * s = s * q * r by ring]
          rw [hT_eq, hT2, hT3, hT4, hT5, hT6]; ring
        have hcomb := mul_le_mul_of_nonneg_left (hdrop_M.trans_eq (by rw [hperm6])) (by norm_num : (0 : ℝ) ≤ 1 / 6)
        linarith
      -- By 2-fold symmetry of `A × A × B`, `winIntDist w2 ≤ M_sw * ∑_{q < r ∈ A, s ∈ B} kernel(q*r*s/N)`!
      have hw2_bd : winIntDist w2 ≤
          M_sw * ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B,
            (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        dsimp [winIntDist]; rw [hQ2, hR2]
        have hf2 : (1 : ℝ) / ((w2.facDen : ℕ) : ℝ) = 1 / 2 := by dsimp [w2]
        rw [hf2]
        have hdrop_M :
            (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if ¬ (q = r ∨ r = s ∨ q = s) then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q else 0) ≤
            M_sw * ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if q ≠ r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
          have hkn := logSmoothLinearKernelC_re_nonneg hΔ_pos (((q * r * s : ℕ) : ℝ) / (N : ℝ))
          by_cases hqr : q = r
          · simp [hqr]
          · simp only [hqr, ne_eq, not_false_eq_true, false_or, ↓reduceIte]
            by_cases hrs : r = s ∨ q = s
            · simp only [hrs, not_true_eq_false, ↓reduceIte]
              exact mul_nonneg hMsw_nn hkn
            · simp only [hrs, not_false_eq_true, ↓reduceIte]
              calc (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * S_sw.mainNotDvd q
                  ≤ (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re * M_sw :=
                    mul_le_mul_of_nonneg_left (hmq_Msw q hq) hkn
                _ = M_sw * (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by ring
        have hsym2 :
            (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if q ≠ r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) =
            2 * ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
          have hord : ∀ q r s : ℕ,
              (if q ≠ r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) =
              (if q < r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) +
              (if r < q then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) := fun q r s => by
            rcases lt_trichotomy q r with h | rfl | h
            · simp [h, h.ne, not_lt.mpr h.le]
            · simp
            · simp [h, h.ne', not_lt.mpr h.le]
          simp_rw [hord, Finset.sum_add_distrib]
          have hsw :
              (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if r < q then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) =
              ∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if q < r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              rw [show r * q * s = q * r * s by ring]
          have hfl :
              (∑ q ∈ A, ∑ r ∈ A, ∑ s ∈ B, if q < r then (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re else 0) =
              ∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
          rw [hsw, hfl]; ring
        have hcomb := mul_le_mul_of_nonneg_left (hdrop_M.trans_eq (by rw [hsym2])) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      -- Combine `A.filter (r < ·)` and `B` (disjoint!) into `∑_{j4 ∈ [y4+1, maxJ4]} ∑_{k4 ∈ [j4, lastR4]} cellTriples j4 k4`!
      have hcomb_0 :
          (∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
          (∑ q ∈ A, ∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
          ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4 := by
        rw [← Finset.sum_add_distrib]
        set Q_big := (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((maxJ4 * h4 : ℕ) : ℝ)))).filter Nat.Prime
        set R_big := (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime
        have hstep_qr :
            (∑ q ∈ A, ((∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
              (∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re))) ≤
            ∑ q ∈ Q_big, ∑ r ∈ R_big.filter (fun r => q < r),
              ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
          have hpt : ∀ q ∈ A,
              (∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ A.filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
              (∑ r ∈ A.filter (fun r => q < r), ∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
              if q ∈ Q_big then
                ∑ r ∈ R_big.filter (fun r => q < r),
                  ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                    (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
              else 0 := fun q hq => by
            rw [← Finset.sum_add_distrib]
            have hqF := Finset.mem_filter.mp hq
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqF.2.1.pos
            have hinner : ∀ r ∈ A.filter (fun r => q < r),
                (∑ s ∈ A.filter (fun s => r < s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
                (∑ s ∈ B, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
                if q ∈ Q_big ∧ r ∈ R_big then
                  ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                    (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re
                else 0 := fun r hr => by
              have hrA := (Finset.mem_filter.mp hr).1
              have hqr : q < r := (Finset.mem_filter.mp hr).2
              have hrF := Finset.mem_filter.mp hrA
              have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrF.2.1.pos
              have hdisjAB : Disjoint (A.filter (fun s => r < s)) B := by
                rw [Finset.disjoint_left]; intro s h1 h2
                have hs1 : (s : ℝ) ≤ Real.exp ((short0U : ℝ) / 100000) :=
                  (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2).trans (Nat.floor_le (Real.exp_pos _).le)
                have hs2 : Real.exp ((short0U : ℝ) / 100000) < (s : ℝ) :=
                  (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1.pos)).mp (Finset.mem_filter.mp h2).2.1
                linarith
              rw [← Finset.sum_union hdisjAB]
              set U_s := A.filter (fun s => r < s) ∪ B
              have hUs_gt_r : ∀ s ∈ U_s, r < s ∧ s.Prime := fun s hs => by
                rcases Finset.mem_union.mp hs with h1 | h2
                · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1⟩
                · have hs_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
                  have hr_le : (r : ℝ) ≤ Real.exp ((short0U : ℝ) / 100000) :=
                    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hrF.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
                  have hs_gt : Real.exp ((short0U : ℝ) / 100000) < (s : ℝ) :=
                    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hs_pr.pos)).mp (Finset.mem_filter.mp h2).2.1
                  exact ⟨by exact_mod_cast lt_of_le_of_lt hr_le hs_gt, hs_pr⟩
              by_cases hmem : q ∈ Q_big ∧ r ∈ R_big
              · simp only [hmem]
                set M_s := Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ)
                have hfilt_s : (∑ s ∈ U_s, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) =
                    ∑ s ∈ U_s.filter (fun s => s ≤ M_s), (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
                  split_ifs with hle; rfl
                  symm
                  have hgt : (N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ < (s : ℝ) :=
                    lt_of_floor_lt (x := (N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ) (by omega : M_s < s)
                  have hu : Real.exp Δ < ((q * r * s : ℕ) : ℝ) / (N : ℝ) := by
                    rw [div_mul_eq_mul_div] at hgt
                    rw [lt_div_iff₀ hNR]; push_cast
                    have := (div_lt_iff₀ (mul_pos hq_pos hr_pos)).mp hgt
                    nlinarith
                  exact (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hu).symm
                rw [hfilt_s]
                have hsub_s : U_s.filter (fun s => s ≤ M_s) ⊆ (Finset.Ioc r M_s).filter Nat.Prime := fun s hs =>
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hUs_gt_r s (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩,
                    (hUs_gt_r s (Finset.mem_filter.mp hs).1).2⟩
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun _ _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
              · simp only [hmem, ↓reduceIte]
                have h0 : ∑ s ∈ U_s, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re = 0 := by
                  refine Finset.sum_eq_zero fun s hs => ?_
                  by_contra hne0
                  obtain ⟨hrs, hspr⟩ := hUs_gt_r s hs
                  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hspr.pos
                  have hle_exp : ((q * r * s : ℕ) : ℝ) / (N : ℝ) ≤ Real.exp Δ := by
                    by_contra hgt; push Not at hgt; exact hne0 (logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hgt)
                  have hlog_sum : Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) ≤ (b : ℝ) + Δ := by
                    have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by
                      push_cast; exact mul_pos (mul_pos hq_pos hr_pos) hs_pos
                    have h1 := Real.log_le_log hqrs_pos ((div_le_iff₀ hNR).mp hle_exp)
                    push_cast at h1
                    rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne',
                      Real.log_mul hq_pos.ne' hr_pos.ne', Real.log_mul (Real.exp_pos _).ne' hNR.ne', Real.log_exp] at h1
                    linarith
                  have hlq_r : Real.log (q : ℝ) < Real.log (r : ℝ) := Real.log_lt_log hq_pos (by exact_mod_cast hqr)
                  have hlr_s : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
                  have hyU_eq : (yU : ℝ) / 100000 = ((y4 * h4 : ℕ) : ℝ) := by rw [hy4_eq]; dsimp [yU]; push_cast; ring
                  have hq_lo : Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ)) < q := by simpa [w6, hyU_eq] using (Finset.mem_Ioc.mp hqF.1).1
                  have hr_lo : Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ)) < r := by simpa [w6, hyU_eq] using (Finset.mem_Ioc.mp hrF.1).1
                  have hq_in : q ∈ Q_big := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, Nat.le_floor ((Real.log_le_iff_le_exp hq_pos).mp ?_)⟩, hqF.2.1⟩
                    have h3q : 3 * Real.log (q : ℝ) < (b : ℝ) + Δ := by linarith
                    have h3m : (b : ℝ) + Δ ≤ 3 * ((maxJ4 * h4 : ℕ) : ℝ) := by
                      have hlm : lastQ4 ≤ maxJ4 := by dsimp [maxJ4]; split_ifs with h; exact Nat.ble_eq.mp h; exact le_rfl
                      have hnat : b + 1 ≤ 3 * (lastQ4 * h4) := by
                        dsimp [lastQ4]; have hh4_pos : 0 < h4 := by dsimp [h4]; omega
                        have hdm := Nat.div_add_mod b (3 * h4); have hml := Nat.mod_lt b (by omega : 0 < 3 * h4)
                        have hmul : (b / (3 * h4) + 1) * (3 * h4) = 3 * ((b / (3 * h4) + 1) * h4) := by ring
                        nlinarith
                      have hnat2 : b + 1 ≤ 3 * (maxJ4 * h4) := hnat.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right h4 hlm))
                      have hnatR : (b : ℝ) + 1 ≤ 3 * ((maxJ4 * h4 : ℕ) : ℝ) := by exact_mod_cast hnat2
                      dsimp [Δ]; linarith
                    linarith
                  have hr_in : r ∈ R_big := by
                    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr_lo, Nat.le_floor ((Real.log_le_iff_le_exp hr_pos).mp ?_)⟩, hrF.2.1⟩
                    have hq_gt_z : ((z4 * h4 : ℕ) : ℝ) < Real.log (q : ℝ) := by
                      have h1 := (Real.lt_log_iff_exp_lt hq_pos).mpr (lt_of_floor_lt hq_lo)
                      have h2 : ((z4 * h4 : ℕ) : ℝ) ≤ ((y4 * h4 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)
                      linarith
                    have h2r : 2 * Real.log (r : ℝ) < (b : ℝ) - ((z4 * h4 : ℕ) : ℝ) + Δ := by linarith
                    have h2l : (b : ℝ) - ((z4 * h4 : ℕ) : ℝ) + Δ ≤ 2 * ((lastR4 * h4 : ℕ) : ℝ) := by
                      have hnat : b + 1 ≤ z4 * h4 + 2 * (lastR4 * h4) := by
                        dsimp [lastR4]; have hh4_pos : 0 < h4 := by dsimp [h4]; omega
                        have hdm := Nat.div_add_mod b h4; rw [Nat.mul_comm] at hdm
                        have hmod := Nat.mod_lt b hh4_pos
                        have h3 : b / h4 + 1 ≤ z4 + 2 * ((b / h4 - z4) / 2 + 1) := by omega
                        have h4m := Nat.mul_le_mul_right h4 h3
                        rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_assoc] at h4m
                        omega
                      have hnatR : (b : ℝ) + 1 ≤ ((z4 * h4 : ℕ) : ℝ) + 2 * ((lastR4 * h4 : ℕ) : ℝ) := by exact_mod_cast hnat
                      dsimp [Δ]; linarith
                    linarith
                  exact hmem ⟨hq_in, hr_in⟩
                rw [h0]
            refine (Finset.sum_le_sum hinner).trans ?_
            by_cases hq_in : q ∈ Q_big
            · simp only [hq_in, true_and, ↓reduceIte, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2⟩
            · simp [hq_in]
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (Finset.mem_filter.mp hq).2)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
        refine hstep_qr.trans ?_
        have hy_le_maxJ : y4 ≤ maxJ4 := by dsimp [maxJ4]; split_ifs with h; exact le_rfl; have : ¬ (lastQ4 ≤ y4) := fun hm => h (Nat.ble_eq.mpr hm); omega
        have hy4_ge1 : 1 ≤ y4 * h4 := by rw [hy4_eq]; have := le_trans hZ300 (Nat.mul_le_mul_right step (by omega : zBin ≤ yBin)); omega
        by_cases hy_le_lastR : y4 ≤ lastR4
        · dsimp only [Q_big]
          rw [hbin_union y4 maxJ4 hy_le_maxJ hy4_ge1, Finset.sum_biUnion (hbin_disj _)]
          refine Finset.sum_le_sum fun j4 hj4 => ?_
          dsimp only [R_big]
          rw [hbin_union y4 lastR4 hy_le_lastR hy4_ge1]
          have hsub_R : ∀ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
              ((Finset.Icc (y4 + 1) lastR4).biUnion (fun k => binPrimes ((k - 1) * h4) (k * h4))).filter (fun r => q < r) ⊆
              (Finset.Icc j4 lastR4).biUnion (fun k => (binPrimes ((k - 1) * h4) (k * h4)).filter (fun r => q < r)) := fun q hq r hr => by
            have hr1 := Finset.mem_biUnion.mp (Finset.mem_filter.mp hr).1
            have hqr : q < r := (Finset.mem_filter.mp hr).2
            rcases hr1 with ⟨k, hk, hrk⟩
            have hq_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            have hr_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hrk).1).2
            have hjk : j4 ≤ k := by
              by_contra hlt
              have hfl : Nat.floor (Real.exp ((k * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((j4 - 1) * h4 : ℕ) : ℝ)) :=
                Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
              omega
            exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hjk, (Finset.mem_Icc.mp hk).2⟩, Finset.mem_filter.mpr ⟨hrk, hqr⟩⟩
          have hle1 :
              (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
                ∑ r ∈ ((Finset.Icc (y4 + 1) lastR4).biUnion (fun k => binPrimes ((k - 1) * h4) (k * h4))).filter (fun r => q < r),
                  ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                    (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
              ∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
                ∑ k4 ∈ Finset.Icc j4 lastR4,
                  ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
                    ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                      (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hdisj_f : (Finset.Icc j4 lastR4 : Set ℕ).PairwiseDisjoint (fun k => (binPrimes ((k - 1) * h4) (k * h4)).filter (fun r => q < r)) :=
              fun k1 hk1 k2 hk2 hne => (hbin_disj _ hk1 hk2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            rw [← Finset.sum_biUnion hdisj_f]
            exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_R q hq) fun _ _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _
          exact hle1.trans_eq Finset.sum_comm
        · -- `lastR4 < y4`, so `R_big` is empty!
          have hfl : Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
          have hR0 : R_big = ∅ := by dsimp [R_big]; rw [Finset.Ioc_eq_empty (not_lt.mpr hfl), Finset.filter_empty]
          rw [hR0]; simp only [Finset.filter_empty, Finset.sum_empty, Finset.sum_const_zero]
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hcellT_nn _ _
      linarith only [hw6_bd, hw2_bd, mul_le_mul_of_nonneg_left hcomb_0 hMsw_nn]
    -- Now sum `hmed_pair` over the 3 disjoint `(lU, rU)` intervals + `hzero_pair`!
    have hzU_le_yU : zU ≤ yU := by dsimp [zU, yU]; nlinarith
    have hlastQU_le_yU : lastQU ≤ yU := by dsimp [lastQU]; split_ifs with h; exact le_rfl; have : ¬ (yU ≤ bU - 2 * yU) := fun hm => h (Nat.ble_eq.mpr hm); omega
    have hbrk1_le_yU : brk1 ≤ yU := by dsimp [brk1, span100]; omega
    have hbrk2_le_yU : brk2 ≤ yU := by dsimp [brk2, span100]; omega
    have hm1 := hmed_pair zU brk1 le_rfl hbrk1_le_yU
    have hm2 := hmed_pair brk1 brk2 (by dsimp [brk1]; omega) hbrk2_le_yU
    have hm3 := hmed_pair brk2 lastQU (by dsimp [brk2]; omega) hlastQU_le_yU
    -- The 3 `Q`-sets `(zU, brk1], (brk1, brk2], (brk2, lastQU]` are pairwise disjoint subsets of `(Ioc ⌊exp(z4*h4)⌋ ⌊exp(y4*h4)⌋).filter Prime`!
    set Q1 := coarseWinQ N ⟨4, zU, brk1, yU, (bU - zU) / 2, yU, (bU - zU) / 2⟩
    set Q2 := coarseWinQ N ⟨4, brk1, brk2, yU, (bU - brk1) / 2, yU, (bU - brk1) / 2⟩
    set Q3 := coarseWinQ N ⟨4, brk2, lastQU, yU, (bU - brk2) / 2, yU, (bU - brk2) / 2⟩
    have hdisj12 : Disjoint Q1 Q2 := by
      rw [Finset.disjoint_left]; intro q h1 h2
      dsimp only [Q1, Q2, coarseWinQ] at h1 h2
      have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hdisj12_3 : Disjoint (Q1 ∪ Q2) Q3 := by
      rw [Finset.disjoint_left]; intro q h1 h3
      dsimp only [Q3, coarseWinQ] at h3
      have a3 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h3).1).1
      rcases Finset.mem_union.mp h1 with ha | hb
      · dsimp only [Q1, coarseWinQ] at ha
        have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2
        have hfl : Nat.floor (Real.exp ((brk1 : ℝ) / 100000)) ≤ Nat.floor (Real.exp ((brk2 : ℝ) / 100000)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast (by dsimp [brk1, brk2]; omega)) (by norm_num)))
        omega
      · dsimp only [Q2, coarseWinQ] at hb
        have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).2; omega
    set Q_zy := (Finset.Ioc (Nat.floor (Real.exp ((z4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ)))).filter Nat.Prime
    have hsub_zy : Q1 ∪ Q2 ∪ Q3 ⊆ Q_zy := fun q hq => by
      have hzU_eq : (zU : ℝ) / 100000 = ((z4 * h4 : ℕ) : ℝ) := by rw [hz4_eq]; dsimp [zU]; push_cast; ring
      have hyU_eq : (yU : ℝ) / 100000 = ((y4 * h4 : ℕ) : ℝ) := by rw [hy4_eq]; dsimp [yU]; push_cast; ring
      have hfl_le : ∀ u v : ℕ, u ≤ v → Nat.floor (Real.exp ((u : ℝ) / 100000)) ≤ Nat.floor (Real.exp ((v : ℝ) / 100000)) := fun u v huv =>
        Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast huv) (by norm_num)))
      rcases Finset.mem_union.mp hq with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · dsimp only [Q1, coarseWinQ] at h1
          have hf := Finset.mem_filter.mp h1; have hi := Finset.mem_Ioc.mp hf.1
          have htop := hfl_le brk1 yU hbrk1_le_yU; rw [hyU_eq] at htop
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, by omega⟩, hf.2.1⟩
          simpa [hzU_eq] using hi.1
        · dsimp only [Q2, coarseWinQ] at h2
          have hf := Finset.mem_filter.mp h2; have hi := Finset.mem_Ioc.mp hf.1
          have hbot := hfl_le zU brk1 (by dsimp [brk1]; omega); rw [hzU_eq] at hbot
          have htop := hfl_le brk2 yU hbrk2_le_yU; rw [hyU_eq] at htop
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hf.2.1⟩
      · dsimp only [Q3, coarseWinQ] at h3
        have hf := Finset.mem_filter.mp h3; have hi := Finset.mem_Ioc.mp hf.1
        have hbot := hfl_le zU brk2 (by dsimp [brk2]; omega); rw [hzU_eq] at hbot
        have htop := hfl_le lastQU yU hlastQU_le_yU; rw [hyU_eq] at htop
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hf.2.1⟩
    set R_yl := (Finset.Ioc (Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ))) (Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)))).filter Nat.Prime
    have hmed_all_le :
        (∑ q ∈ Q1, S_sw.mainNotDvd q * ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
        (∑ q ∈ Q2, S_sw.mainNotDvd q * ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) +
        (∑ q ∈ Q3, S_sw.mainNotDvd q * ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
        M_sw * ∑ j4 ∈ Finset.Icc (z4 + 1) y4,
          (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
            ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4 := by
      rw [← Finset.sum_union hdisj12, ← Finset.sum_union hdisj12_3]
      have hdrop_q :
          (∑ q ∈ Q1 ∪ Q2 ∪ Q3, S_sw.mainNotDvd q * ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
          ∑ q ∈ Q_zy, (M_sw * (if (q : ℝ) ≤ Zc then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1)) *
            ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := by
        refine (Finset.sum_le_sum fun q hq => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_zy fun _ _ _ =>
            mul_nonneg (mul_nonneg hMsw_nn (by split_ifs; exact div_nonneg (by unfold SCALE; norm_num) (by unfold SCALE; norm_num); exact zero_le_one))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _))
        have hq_pr_nd : q.Prime ∧ ¬ q ∣ N := by
          rcases Finset.mem_union.mp hq with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (Finset.mem_filter.mp h1).2
            · exact (Finset.mem_filter.mp h2).2
          · exact (Finset.mem_filter.mp h3).2
        have hq_gtZ : Real.exp ((zBin * step : ℕ) : ℝ) < (q : ℝ) := by
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hsub_zy hq)).1).1
          rw [hz4_eq] at h1
          exact lt_of_floor_lt h1
        exact mul_le_mul_of_nonneg_right (hS_main_le q hq_pr_nd.1 hq_pr_nd.2 hq_gtZ).2
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _)
      refine hdrop_q.trans ?_
      have hz4_ge1 : 1 ≤ z4 * h4 := by rw [hz4_eq]; omega
      have hy4_ge1 : 1 ≤ y4 * h4 := by rw [hy4_eq]; have := le_trans hZ300 (Nat.mul_le_mul_right step (by omega : zBin ≤ yBin)); omega
      dsimp only [Q_zy]
      rw [hbin_union z4 y4 (by dsimp [z4, y4]; omega) hz4_ge1, Finset.sum_biUnion (hbin_disj _), Finset.mul_sum]
      refine Finset.sum_le_sum fun j4 hj4 => ?_
      have hj4_le_y4 : j4 ≤ y4 := (Finset.mem_Icc.mp hj4).2
      have hsp_j4 : ∀ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
          (if (q : ℝ) ≤ Zc then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) ≤
          if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1 := fun q hq => by
        by_cases hjc : j4 ≤ cLim4
        · simp only [hjc, ↓reduceIte]
          split_ifs; exact le_rfl; rw [le_div_iff₀ (by unfold SCALE; norm_num)]; linarith
        · have hc4_le_y4 : c4 ≤ y4 := by
            have hcy : cutoff ≤ yBin := Nat.le_of_mul_le_mul_right (by omega : cutoff * step ≤ yBin * step) (by omega)
            dsimp [c4, y4]; omega
          have hc4_lt_j4 : c4 < j4 := by
            dsimp [cLim4] at hjc; simp only [Nat.ble_eq.mpr hc4_le_y4, ↓reduceIte] at hjc; omega
          have hq_gt_Zc : Zc < (q : ℝ) := by
            have h1 := lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
            have h2 : Zc ≤ Real.exp (((j4 - 1) * h4 : ℕ) : ℝ) := by
              dsimp [Zc]; rw [← hc4_eq]
              exact Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega))
            exact lt_of_le_of_lt h2 h1
          simp [hjc, not_le.mpr hq_gt_Zc]
      have hstep_j :
          (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
            (M_sw * (if (q : ℝ) ≤ Zc then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1)) *
              ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
          M_sw * ((if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
            ∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
              ∑ r ∈ R_yl, ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) := by
        rw [← mul_assoc M_sw, Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsp_j4 q hq) hMsw_nn)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logSmoothLinearKernelC_re_nonneg hΔ_pos _)
      refine hstep_j.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by split_ifs; exact div_nonneg (by unfold SCALE; norm_num) (by unfold SCALE; norm_num); exact zero_le_one)) hMsw_nn)
      by_cases hy_le_lastR : y4 ≤ lastR4
      · dsimp only [R_yl]; rw [hbin_union y4 lastR4 hy_le_lastR hy4_ge1]
        have hq_lt_r : ∀ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4), ∀ k4 ∈ Finset.Icc (y4 + 1) lastR4,
            ∀ r ∈ binPrimes ((k4 - 1) * h4) (k4 * h4), q < r := fun q hq k4 hk4 r hr => by
          have hq_hi := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
          have hr_lo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
          have hfl : Nat.floor (Real.exp ((j4 * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (((k4 - 1) * h4 : ℕ) : ℝ)) :=
            Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by have := (Finset.mem_Icc.mp hk4).1; omega)))
          omega
        have hrew_r :
            (∑ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
              ∑ r ∈ (Finset.Icc (y4 + 1) lastR4).biUnion (fun k => binPrimes ((k - 1) * h4) (k * h4)),
                ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                  (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) =
            ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4 := by
          have h1 : ∀ q ∈ binPrimes ((j4 - 1) * h4) (j4 * h4),
              (∑ r ∈ (Finset.Icc (y4 + 1) lastR4).biUnion (fun k => binPrimes ((k - 1) * h4) (k * h4)),
                ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                  (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) =
              ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4,
                ∑ r ∈ (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r),
                  ∑ s ∈ (Finset.Ioc r (Nat.floor ((N : ℝ) / ((q : ℝ) * (r : ℝ)) * Real.exp Δ))).filter Nat.Prime,
                    (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := fun q hq => by
            rw [Finset.sum_biUnion (hbin_disj _)]
            refine Finset.sum_congr rfl fun k4 hk4 => ?_
            have hfe : (binPrimes ((k4 - 1) * h4) (k4 * h4)).filter (fun r => q < r) = binPrimes ((k4 - 1) * h4) (k4 * h4) :=
              Finset.filter_true_of_mem fun r hr => hq_lt_r q hq k4 hk4 r hr
            rw [hfe]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        exact hrew_r.le
      · have hfl : Nat.floor (Real.exp ((lastR4 * h4 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((y4 * h4 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right h4 (by omega)))
        have hR0 : R_yl = ∅ := by dsimp [R_yl]; rw [Finset.Ioc_eq_empty (not_lt.mpr hfl), Finset.filter_empty]
        rw [hR0]; simp only [Finset.sum_empty, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun _ _ => hcellT_nn _ _
    -- Combine `med` + `zeroMed` windows!
    have hwins_if : wins = if Nat.ble (3 * yU + 1) bU = true then
        [⟨4, zU, brk1, yU, (bU - zU) / 2, yU, (bU - zU) / 2⟩,
         ⟨2, zU, brk1, yU, (bU - zU) / 2, (bU - zU) / 2, bU - zU - yU⟩,
         ⟨4, brk1, brk2, yU, (bU - brk1) / 2, yU, (bU - brk1) / 2⟩,
         ⟨2, brk1, brk2, yU, (bU - brk1) / 2, (bU - brk1) / 2, bU - brk1 - yU⟩,
         ⟨4, brk2, lastQU, yU, (bU - brk2) / 2, yU, (bU - brk2) / 2⟩,
         ⟨2, brk2, lastQU, yU, (bU - brk2) / 2, (bU - brk2) / 2, bU - brk2 - yU⟩,
         ⟨6, yU, (bU - yU) / 2, yU, (bU - yU) / 2, yU, (bU - yU) / 2⟩,
         ⟨2, yU, (bU - yU) / 2, yU, (bU - yU) / 2, (bU - yU) / 2, bU - 2 * yU⟩]
      else
        [⟨4, zU, brk1, yU, (bU - zU) / 2, yU, (bU - zU) / 2⟩,
         ⟨2, zU, brk1, yU, (bU - zU) / 2, (bU - zU) / 2, bU - zU - yU⟩,
         ⟨4, brk1, brk2, yU, (bU - brk1) / 2, yU, (bU - brk1) / 2⟩,
         ⟨2, brk1, brk2, yU, (bU - brk1) / 2, (bU - brk1) / 2, bU - brk1 - yU⟩,
         ⟨4, brk2, lastQU, yU, (bU - brk2) / 2, yU, (bU - brk2) / 2⟩,
         ⟨2, brk2, lastQU, yU, (bU - brk2) / 2, (bU - brk2) / 2, bU - brk2 - yU⟩] := rfl
    rw [hwins_if, mul_add, ← mul_assoc M_sw (1 / 2 : ℝ), mul_comm M_sw (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ) M_sw]
    by_cases h3y : Nat.ble (3 * yU + 1) bU = true
    · simp only [h3y, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hz := hzero_pair h3y
      linarith only [hm1, hm2, hm3, hmed_all_le, hz]
    · simp only [h3y, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hzero_nn : 0 ≤ ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hcellT_nn _ _
      linarith only [hm1, hm2, hm3, hmed_all_le, mul_nonneg hMsw_nn hzero_nn]
  -- Piece D: Split `cellTriples j4 k4` into interior (`qLow + 2 * rLow < b`, bounded by `foldRes`!)
  -- and boundary edge (`qLow + 2 * rLow = b`, bounded by `edge_slice_qLow_2rLow_eq_b_le`!)!
  have hcell_split : ∀ j4 k4 : ℕ, (z4 + 1 ≤ j4) → (j4 ≤ k4) →
      cellTriples j4 k4 =
        (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0) +
        (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) := by
    intro j4 k4 hj4 hk4
    by_cases hlt : (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b
    · have hne : (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) ≠ b := by omega
      simp [hlt, hne]
    · by_cases heq : (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b
      · simp [heq]
      · have hgt : b < (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) := by omega
        simp only [hlt, heq, ↓reduceIte, add_zero]
        dsimp [cellTriples]
        refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hq_gt := lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
        have hr_gt := lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        have hrs : r < s := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (Real.exp_pos _) hq_gt
        have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (Real.exp_pos _) hr_gt
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_gt : (b : ℝ) + Δ < Real.log (q : ℝ) + Real.log (r : ℝ) + Real.log (s : ℝ) := by
          have hlq := (Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt
          have hlr := (Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt
          have hls : Real.log (r : ℝ) < Real.log (s : ℝ) := Real.log_lt_log hr_pos (by exact_mod_cast hrs)
          have hgtR : (b : ℝ) + 1 ≤ (((j4 - 1) * h4 : ℕ) : ℝ) + 2 * (((k4 - 1) * h4 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ (j4 - 1) * h4 + 2 * ((k4 - 1) * h4))
          dsimp [Δ]; linarith
        have hu_gt : Real.exp Δ < ((q * r * s : ℕ) : ℝ) / (N : ℝ) := by
          have hqrs_pos : (0 : ℝ) < ((q * r * s : ℕ) : ℝ) := by
            push_cast; exact mul_pos (mul_pos hq_pos hr_pos) hs_pos
          rw [lt_div_iff₀ hNR, ← Real.exp_log hNR, ← Real.exp_add, add_comm]
          refine (Real.lt_log_iff_exp_lt hqrs_pos).mp ?_
          push_cast; rw [Real.log_mul (mul_pos hq_pos hr_pos).ne' hs_pos.ne', Real.log_mul hq_pos.ne' hr_pos.ne']
          linarith
        exact logSmoothLinearKernelC_re_eq_zero_of_gt' hΔ_pos hu_gt
  -- Verify `4 * k4 ≤ g.maxBin ∧ 4 * k4 * g.step ≤ 60000` for all `j4 ≤ maxJ4` and `k4 ≤ lastR4`!
  have hgMax : 3 * b ≤ 5 * (g.maxBin * g.step) := by rw [← Nat.mul_assoc]; exact hGridMax
  have hst64 : step ≤ 64 := by
    have hg' := hg; unfold checkSingleCoarseGrid at hg'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg'; omega
  have hh4_le256 : h4 ≤ 256 := by dsimp [h4]; omega
  have hmaxJ4_ok : ∀ j4, j4 ≤ maxJ4 → 4 * j4 ≤ g.maxBin ∧ 4 * j4 * g.step ≤ 60000 := by
    intro j4 hj4
    have hstep_pos : 0 < g.step := by omega
    have h4j_le : 5 * (4 * j4 * g.step) ≤ 3 * b := by
      rw [hg_step]
      dsimp [maxJ4] at hj4
      split_ifs at hj4 with h
      · -- `j4 ≤ y4`
        have h4j_y : 4 * j4 ≤ yBin := by dsimp [y4] at hj4; omega
        have hcap' : 5 * (ordCap * step) ≤ 3 * a := by rw [← Nat.mul_assoc]; exact hcap
        have h5 : 5 * (4 * j4 * step) ≤ 5 * (ordCap * step) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right step (le_trans h4j_y hy_ord))
        omega
      · -- `j4 ≤ lastQ4 = b / (3 * h4) + 1`
        have hmul_j : j4 * h4 ≤ b / 3 + h4 := by
          dsimp [lastQ4] at hj4
          have h1 : (b / (3 * h4)) * (3 * h4) ≤ b := Nat.div_mul_le_self b (3 * h4)
          have h2a : 3 * ((b / (3 * h4)) * h4) ≤ b := by
            have : 3 * ((b / (3 * h4)) * h4) = (b / (3 * h4)) * (3 * h4) := by ring
            omega
          have h2 : (b / (3 * h4)) * h4 ≤ b / 3 := by omega
          have h3 : j4 * h4 ≤ (b / (3 * h4) + 1) * h4 := Nat.mul_le_mul_right h4 hj4
          rw [Nat.add_mul, one_mul] at h3; omega
        have heq_j : 4 * j4 * step = j4 * h4 := by dsimp [h4]; ring
        rw [heq_j]; omega
    refine ⟨?_, by omega⟩
    have h2 : 4 * j4 * g.step ≤ g.maxBin * g.step := by omega
    exact Nat.le_of_mul_le_mul_right h2 hstep_pos
  have hlastR4_ok : ∀ k4, k4 ≤ lastR4 → 4 * k4 ≤ g.maxBin ∧ 4 * k4 * g.step ≤ 60000 := by
    intro k4 hk4
    have hstep_pos : 0 < g.step := by omega
    have h4k_le : 5 * (4 * k4 * g.step) ≤ 3 * b := by
      rw [hg_step]
      have h1 : k4 * h4 ≤ ((b / h4 - z4) / 2 + 1) * h4 := Nat.mul_le_mul_right h4 hk4
      have h2 : ((b / h4 - z4) / 2) * h4 ≤ b / 2 := by
        have hdm := Nat.div_mul_le_self b h4
        have h2a : 2 * ((b / h4 - z4) / 2) ≤ b / h4 := by generalize b / h4 = q; omega
        have h2b := Nat.mul_le_mul_right h4 h2a
        rw [Nat.mul_assoc] at h2b; omega
      rw [Nat.add_mul, one_mul] at h1
      have heq_k : 4 * k4 * step = k4 * h4 := by dsimp [h4]; ring
      rw [heq_k]; omega
    refine ⟨?_, by omega⟩
    have h2 : 4 * k4 * g.step ≤ g.maxBin * g.step := by omega
    exact Nat.le_of_mul_le_mul_right h2 hstep_pos
  -- Induction on the outer `List.range (maxJ4 - z4)` fold!
  have hfold_outer : ∀ (n : ℕ), n ≤ maxJ4 - z4 →
      let res := (List.range n).foldl (fun (acc : ℤ × ℤ × ℤ) dj =>
        let j4 := z4 + 1 + dj
        let mj := g.mass4Tab.get j4
        let qLow := (j4 - 1) * h4
        let kStart := if Nat.ble (y4 + 1) j4 then j4 else y4 + 1
        let kCount := if Nat.ble kStart lastR4 then lastR4 - kStart + 1 else 0
        let rowSum := sumTripleMassK gs g a b h4 j4 mj qLow kCount kStart 0
        if Nat.ble j4 y4 then
          let om := ceilDiv (b2Z * rowSum) d30
          let spAdd := if Nat.ble j4 cLim4 then ceilDiv om (SCALE - 2) else 0
          (acc.1, acc.2.1 + om, acc.2.2 + spAdd)
        else
          (acc.1 + rowSum, acc.2.1, acc.2.2)) ((0 : ℤ), (0 : ℤ), (0 : ℤ))
      0 ≤ res.1 ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2 ∧
      (∑ j4 ∈ (Finset.Icc (z4 + 1) (z4 + n)).filter (fun j4 => j4 ≤ y4),
        (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
          (2 * (b : ℝ)) *
            ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4,
              if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) ≤
        ((res.2.1 + res.2.2 : ℤ) : ℝ) / (SCALE : ℝ) ∧
      (∑ j4 ∈ (Finset.Icc (z4 + 1) (z4 + n)).filter (fun j4 => ¬ j4 ≤ y4),
        ∑ k4 ∈ Finset.Icc j4 lastR4,
          if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) ≤
        (res.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n' ih =>
      intro hn_le
      have hih := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      set acc := (List.range n').foldl _ ((0 : ℤ), (0 : ℤ), (0 : ℤ))
      set j4 := z4 + 1 + n'
      have hj4_ge2 : 2 ≤ j4 := by dsimp [j4, z4]; omega
      have hj4_le_max : j4 ≤ maxJ4 := by dsimp [j4]; omega
      have hj4_ok := hmaxJ4_ok j4 hj4_le_max
      have hmj := checkGridMass4Range_sound hGRH hprimes hg hj4_ge2 hj4_ok.1 hj4_ok.2
      have hh4_g : h4 = 4 * g.step := by dsimp [h4]; omega
      rw [← hh4_g] at hmj
      set kStart := if Nat.ble (y4 + 1) j4 then j4 else y4 + 1
      set kCount := if Nat.ble kStart lastR4 then lastR4 - kStart + 1 else 0
      have hkStart_ge : j4 ≤ kStart := by
        dsimp [kStart]; split_ifs with h; exact le_rfl; have : ¬ (y4 + 1 ≤ j4) := fun hm => h (Nat.ble_eq.mpr hm); omega
      have hrow := sumTripleMassK_sound hGRH hGrids hg hh4_g hab hN hlogN_lo hlogN_hi hj4_ge2
        (hZ300.trans (by rw [← hz4_eq]; exact Nat.mul_le_mul_right h4 (by omega))) hmj.1 hmj.2 kCount kStart 0 le_rfl hkStart_ge
        (fun k4 h1 h2 => hlastR4_ok k4 (by
          dsimp [kCount] at h2; split_ifs at h2 with h
          · have := Nat.ble_eq.mp h; omega
          · omega))
      have hIco_eq : Finset.Ico kStart (kStart + kCount) = Finset.Icc kStart lastR4 := by
        dsimp [kCount]; by_cases h : Nat.ble kStart lastR4 = true
        · simp only [h, ↓reduceIte]; have := Nat.ble_eq.mp h
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero]
          have : ¬ (kStart ≤ lastR4) := fun hm => h (Nat.ble_eq.mpr hm)
          rw [Finset.Ico_self, Finset.Icc_eq_empty (by omega)]
      have hrow_bd : (∑ k4 ∈ Finset.Icc kStart lastR4,
          if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) ≤
          (sumTripleMassK gs g a b h4 j4 (g.mass4Tab.get j4) ((j4 - 1) * h4) kCount kStart 0 : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by
        have h2 := hrow.2; rw [hIco_eq] at h2; simp only [Int.cast_zero, zero_div, zero_add] at h2
        exact h2
      have hIcc_ins : Finset.Icc (z4 + 1) (z4 + (n' + 1)) = insert j4 (Finset.Icc (z4 + 1) (z4 + n')) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, j4]; omega
      have hj4_ni : j4 ∉ Finset.Icc (z4 + 1) (z4 + n') := by simp [j4]
      set rowSum := sumTripleMassK gs g a b h4 j4 (g.mass4Tab.get j4) ((j4 - 1) * h4) kCount kStart 0
      by_cases hjy : Nat.ble j4 y4 = true
      · simp only [hjy, ↓reduceIte]
        have hj4_le_y4 : j4 ≤ y4 := Nat.ble_eq.mp hjy
        have hkStart_eq : kStart = y4 + 1 := by
          dsimp [kStart]; have hbf : Nat.ble (y4 + 1) j4 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
          rw [hbf]; rfl
        rw [hkStart_eq] at hrow_bd
        set om := ceilDiv (b2Z * rowSum) d30
        set spAdd := if Nat.ble j4 cLim4 then ceilDiv om (SCALE - 2) else 0
        have hd30_pos : (0 : ℤ) < d30 := by dsimp [d30]; positivity
        have hom_nn : 0 ≤ om := ceilDiv_nonneg_local (mul_nonneg (Int.natCast_nonneg _) hrow.1) hd30_pos
        have hsp_nn : 0 ≤ spAdd := by
          dsimp [spAdd]; split_ifs
          · exact ceilDiv_nonneg_local hom_nn (by unfold SCALE; decide)
          · exact le_rfl
        have hom_bd : (2 * (b : ℝ)) * ((rowSum : ℝ) / (2 * (SCALE : ℝ) ^ 3)) ≤ (om : ℝ) / (SCALE : ℝ) := by
          have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (b2Z * rowSum) hd30_pos) hS.le
          have hrew : ((b2Z * rowSum : ℤ) : ℝ) / (d30 : ℝ) / (SCALE : ℝ) = (2 * (b : ℝ)) * ((rowSum : ℝ) / (2 * (SCALE : ℝ) ^ 3)) := by
            dsimp [b2Z, d30]; push_cast; field_simp [hS.ne']
          exact hrew.symm.le.trans hcd
        have hj_term :
            (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
              (2 * (b : ℝ)) *
                (∑ k4 ∈ Finset.Icc (y4 + 1) lastR4,
                  if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) ≤
            ((om + spAdd : ℤ) : ℝ) / (SCALE : ℝ) := by
          have h1 : (2 * (b : ℝ)) * ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4,
              (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) ≤
              (om : ℝ) / (SCALE : ℝ) :=
            (mul_le_mul_of_nonneg_left hrow_bd (by positivity)).trans hom_bd
          by_cases hjc : j4 ≤ cLim4
          · have hbt : Nat.ble j4 cLim4 = true := Nat.ble_eq.mpr hjc
            simp only [hjc, ↓reduceIte]
            have hsp_eq : spAdd = ceilDiv om (SCALE - 2) := by dsimp [spAdd]; rw [hbt]; rfl
            rw [hsp_eq]
            have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real om (by unfold SCALE; decide : (0 : ℤ) < SCALE - 2)) hS.le
            have hcast : ((om + ceilDiv om (SCALE - 2) : ℤ) : ℝ) / (SCALE : ℝ) =
                (om : ℝ) / (SCALE : ℝ) + (ceilDiv om (SCALE - 2) : ℝ) / (SCALE : ℝ) := by push_cast; ring
            have hrew : (((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2)) * ((om : ℝ) / (SCALE : ℝ)) =
                (om : ℝ) / (SCALE : ℝ) + (om : ℝ) / (((SCALE - 2 : ℤ) : ℝ)) / (SCALE : ℝ) := by
              push_cast; field_simp [hS.ne', (by unfold SCALE; norm_num : (SCALE : ℝ) - 2 ≠ 0)]; ring
            have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by unfold SCALE; norm_num : (0 : ℝ) ≤ (SCALE : ℝ) - 1) (by unfold SCALE; norm_num : (0 : ℝ) ≤ (SCALE : ℝ) - 2))
            rw [mul_assoc, hcast]; linarith only [hmul, hrew, hcd]
          · have hbf : Nat.ble j4 cLim4 = false := Bool.eq_false_iff.mpr fun h => hjc (Nat.ble_eq.mp h)
            have hsp_eq : spAdd = 0 := by dsimp [spAdd]; rw [hbf]; rfl
            simp only [hjc, ↓reduceIte, one_mul, hsp_eq, add_zero]
            exact h1
        refine ⟨hih.1, add_nonneg hih.2.1 hom_nn, add_nonneg hih.2.2.1 hsp_nn, ?_, ?_⟩
        · rw [hIcc_ins, Finset.filter_insert]
          simp only [hj4_le_y4, ↓reduceIte]
          rw [Finset.sum_insert (fun h => hj4_ni (Finset.mem_filter.mp h).1)]
          have hcast : ((acc.2.1 + om + (acc.2.2 + spAdd) : ℤ) : ℝ) / (SCALE : ℝ) =
              ((om + spAdd : ℤ) : ℝ) / (SCALE : ℝ) + ((acc.2.1 + acc.2.2 : ℤ) : ℝ) / (SCALE : ℝ) := by push_cast; ring
          rw [hcast]; exact add_le_add hj_term hih.2.2.2.1
        · rw [hIcc_ins, Finset.filter_insert]
          simp only [hj4_le_y4, not_true_eq_false, ↓reduceIte]
          exact hih.2.2.2.2
      · simp only [hjy, Bool.false_eq_true, ↓reduceIte]
        have hj4_gt_y4 : ¬ j4 ≤ y4 := fun h => hjy (Nat.ble_eq.mpr h)
        have hkStart_eq : kStart = j4 := by
          dsimp [kStart]; have hbt : Nat.ble (y4 + 1) j4 = true := Nat.ble_eq.mpr (by omega)
          rw [hbt]; rfl
        rw [hkStart_eq] at hrow_bd
        refine ⟨add_nonneg hih.1 hrow.1, hih.2.1, hih.2.2.1, ?_, ?_⟩
        · rw [hIcc_ins, Finset.filter_insert]
          simp only [hj4_gt_y4, ↓reduceIte]
          exact hih.2.2.2.1
        · rw [hIcc_ins, Finset.filter_insert]
          simp only [hj4_gt_y4, not_false_eq_true, ↓reduceIte]
          rw [Finset.sum_insert (fun h => hj4_ni (Finset.mem_filter.mp h).1)]
          have hcast : ((acc.1 + rowSum : ℤ) : ℝ) / (2 * (SCALE : ℝ) ^ 3) =
              (rowSum : ℝ) / (2 * (SCALE : ℝ) ^ 3) + (acc.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by push_cast; ring
          rw [hcast]; exact add_le_add hrow_bd hih.2.2.2.2
  have houter := hfold_outer (maxJ4 - z4) le_rfl
  have hz4_add : z4 + (maxJ4 - z4) = maxJ4 := by
    have : z4 ≤ maxJ4 := by
      dsimp [maxJ4, z4, y4]; split_ifs with h
      · omega
      · have : ¬ (lastQ4 ≤ y4) := fun hm => h (Nat.ble_eq.mpr hm); omega
    omega
  have hfilt_le : (Finset.Icc (z4 + 1) (z4 + (maxJ4 - z4))).filter (fun j4 => j4 ≤ y4) = Finset.Icc (z4 + 1) y4 := by
    rw [hz4_add]; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    have : y4 ≤ maxJ4 := by dsimp [maxJ4]; split_ifs with h; exact le_rfl; have : ¬ (lastQ4 ≤ y4) := fun hm => h (Nat.ble_eq.mpr hm); omega
    omega
  have hfilt_gt : (Finset.Icc (z4 + 1) (z4 + (maxJ4 - z4))).filter (fun j4 => ¬ j4 ≤ y4) = Finset.Icc (y4 + 1) maxJ4 := by
    rw [hz4_add]; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    have : z4 ≤ y4 := by dsimp [z4, y4]; omega
    omega
  have houter_1 := houter.2.2.2.1; rw [hfilt_le] at houter_1
  have houter_0 := houter.2.2.2.2; rw [hfilt_gt] at houter_0
  -- Combine `hIntDist_le_cells` with `hcell_split`, `houter_1`, `houter_0`, and `edge_slice_qLow_2rLow_eq_b_le`!
  have hIntDist_bd :
      Real.log (N : ℝ) * (wins.map winIntDist).sum ≤
        M_sw * modeVolumeX .linear (N : ℝ) * ((centre10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) +
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) := by
    have hlogN_mul : Real.log (N : ℝ) * (N : ℝ) ≤ modeVolumeX .linear (N : ℝ) * (2 * (b : ℝ)) := by
      unfold modeVolumeX modeNormConst; nlinarith
    have hsp_ge1 : (1 : ℝ) ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := by
      rw [one_le_div (by unfold SCALE; norm_num)]; linarith
    have hedge := edge_slice_qLow_2rLow_eq_b_le hGRH (b := b) (h4 := h4) (z4 := z4) (maxJ4 := maxJ4) (lastR4 := lastR4)
      hN (by omega) (by dsimp [h4]; omega) (by rw [hz4_eq]; exact hZ300) hlogN_hi
    -- Split `oneMed` sum + `zeroMed` sum via `hcell_split`!
    have hone_split :
        (∑ j4 ∈ Finset.Icc (z4 + 1) y4,
          (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) * ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4) ≤
        ((N : ℝ) * Real.exp (2 * Δ)) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
          ∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4,
            if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0 := by
      have h1 : ∀ j4 ∈ Finset.Icc (z4 + 1) y4,
          (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) * ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4 ≤
          (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
            ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0) +
          ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
            ∑ k4 ∈ Finset.Icc j4 lastR4, (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) := fun j4 hj4 => by
        have hj4I := Finset.mem_Icc.mp hj4
        have hsp_le : (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := by
          split_ifs; exact div_le_div_of_nonneg_right (by linarith) (by unfold SCALE; norm_num); exact hsp_ge1
        have hsp_nn : 0 ≤ (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) := by
          split_ifs; exact div_nonneg (by unfold SCALE; norm_num) (by unfold SCALE; norm_num); exact zero_le_one
        have heq_k : ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4 =
            (∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0) +
            (∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k4 hk4 => hcell_split j4 k4 hj4I.1 (by have := (Finset.mem_Icc.mp hk4).1; omega)
        rw [heq_k, mul_add]
        refine add_le_add le_rfl ?_
        have hsub_k : Finset.Icc (y4 + 1) lastR4 ⊆ Finset.Icc j4 lastR4 := fun k hk => by
          simp only [Finset.mem_Icc] at hk ⊢; omega
        exact mul_le_mul hsp_le (Finset.sum_le_sum_of_subset_of_nonneg hsub_k fun _ _ _ => by split_ifs; exact hcellT_nn _ _; exact le_rfl)
          (Finset.sum_nonneg fun _ _ => by split_ifs; exact hcellT_nn _ _; exact le_rfl)
          (div_nonneg hS.le (by unfold SCALE; norm_num))
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add ?_ le_rfl
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hrew :
          (∑ j4 ∈ Finset.Icc (z4 + 1) y4,
            (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) *
              ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, (if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0)) =
          ((N : ℝ) * Real.exp (2 * Δ)) * ((1 / (2 * (b : ℝ))) *
            ∑ j4 ∈ Finset.Icc (z4 + 1) y4,
              (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) * (2 * (b : ℝ)) *
                ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4,
                  if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j4 _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k4 _ => ?_
        by_cases hlt : (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b
        · simp only [hlt, ↓reduceIte]
          field_simp [hb_pos.ne', hNR.ne', (Real.exp_pos _).ne']
        · simp only [hlt, ↓reduceIte]
          ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left houter_1 (by positivity)) (by positivity)
    have hzero_split :
        (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4) ≤
        ((N : ℝ) * Real.exp (2 * Δ)) * ((foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) +
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
          ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4,
            if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0 := by
      have heq_0 : (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4) =
          (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0) +
          (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j4 hj4 => Finset.sum_congr rfl fun k4 hk4 =>
          hcell_split j4 k4 (by have := (Finset.mem_Icc.mp hj4).1; dsimp [z4, y4]; omega) (Finset.mem_Icc.mp hk4).1
      rw [heq_0]
      refine add_le_add ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hcellT_nn _ _; exact le_rfl) hsp_ge1)
      have hrew : (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4,
            if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 else 0) =
          ((N : ℝ) * Real.exp (2 * Δ)) *
            ∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4,
              if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) < b then cellTriples j4 k4 / ((N : ℝ) * Real.exp (2 * Δ)) else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j4 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k4 _ => ?_
        split_ifs
        · field_simp [hNR.ne', (Real.exp_pos _).ne']
        · ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left houter_0 (by positivity)
    -- Combine the two disjoint edge sums `[z4+1, y4] ∪ [y4+1, maxJ4] = [z4+1, maxJ4]`!
    have hedge_union :
        (∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) +
        (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) =
        ∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0 := by
      have hdisj : Disjoint (Finset.Icc (z4 + 1) y4) (Finset.Icc (y4 + 1) maxJ4) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hun : Finset.Icc (z4 + 1) y4 ∪ Finset.Icc (y4 + 1) maxJ4 = Finset.Icc (z4 + 1) maxJ4 := by
        have hy_max : y4 ≤ maxJ4 := by dsimp [maxJ4]; split_ifs with h; exact le_rfl; have : ¬ (lastQ4 ≤ y4) := fun hm => h (Nat.ble_eq.mpr hm); omega
        have hz_y : z4 ≤ y4 := by dsimp [z4, y4]; omega
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [← Finset.sum_union hdisj, hun]
    have hhalf_edge :
        (1 / 2 : ℝ) * (∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) ≤
        ∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0 := by
      have hnn : 0 ≤ ∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exact hcellT_nn _ _; exact le_rfl
      linarith
    have hzeroMed_bd : (2 * (b : ℝ)) * ((foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) ≤ (zeroMed : ℝ) / (SCALE : ℝ) := by
      have hd30_pos : (0 : ℤ) < d30 := by dsimp [d30]; positivity
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (b2Z * foldRes.1) hd30_pos) hS.le
      have hrew : ((b2Z * foldRes.1 : ℤ) : ℝ) / (d30 : ℝ) / (SCALE : ℝ) = (2 * (b : ℝ)) * ((foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) := by
        dsimp [b2Z, d30]; push_cast; field_simp [hS.ne']
      exact hrew.symm.le.trans hcd
    have hhalf_one_bd : (1 / 2 : ℝ) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ)) ≤
        (ceilDiv (foldRes.2.1 + foldRes.2.2) 2 : ℝ) / (SCALE : ℝ) := by
      have hcd := div_le_div_of_nonneg_right (le_ceilDiv_real (foldRes.2.1 + foldRes.2.2) (by decide : (0 : ℤ) < 2)) hS.le
      have hrew : ((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) / (SCALE : ℝ) =
          (1 / 2 : ℝ) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ)) := by push_cast; ring
      exact hrew.symm.le.trans hcd
    have hcentre_cast : (centre10 : ℝ) / (SCALE : ℝ) =
        (zeroMed : ℝ) / (SCALE : ℝ) + (ceilDiv (foldRes.2.1 + foldRes.2.2) 2 : ℝ) / (SCALE : ℝ) := by
      dsimp [centre10]; push_cast; ring
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hmain_part :
        Real.log (N : ℝ) * ((N : ℝ) * Real.exp (2 * Δ) *
          ((1 / 2 : ℝ) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
            (foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3))) ≤
        modeVolumeX .linear (N : ℝ) * ((centre10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
      have hnn_in : 0 ≤ (1 / 2 : ℝ) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
          (foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3) := by
        have h1 : 0 ≤ foldRes.1 := houter.1
        have h2 : 0 ≤ foldRes.2.1 + foldRes.2.2 := add_nonneg houter.2.1 houter.2.2.1
        have h1R : (0 : ℝ) ≤ (foldRes.1 : ℝ) := by exact_mod_cast h1
        have h2R : (0 : ℝ) ≤ ((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) := by exact_mod_cast h2
        positivity
      calc _ = (Real.log (N : ℝ) * (N : ℝ)) * Real.exp (2 * Δ) *
              ((1 / 2 : ℝ) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
                (foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) := by ring
        _ ≤ (modeVolumeX .linear (N : ℝ) * (2 * (b : ℝ))) * Real.exp (2 * Δ) *
              ((1 / 2 : ℝ) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
                (foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) := by gcongr
        _ = modeVolumeX .linear (N : ℝ) *
              ((1 / 2 : ℝ) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ)) +
                (2 * (b : ℝ)) * ((foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3))) * Real.exp (2 * Δ) := by
            field_simp [hb_pos.ne']
        _ ≤ modeVolumeX .linear (N : ℝ) * ((centre10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
            rw [hcentre_cast, add_comm ((zeroMed : ℝ) / (SCALE : ℝ))]
            have : 0 ≤ modeVolumeX .linear (N : ℝ) := by unfold modeVolumeX modeNormConst; positivity
            gcongr
    have hedge_part :
        Real.log (N : ℝ) * (((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (1 / (4 * (b : ℝ) * (SCALE : ℝ))))) ≤
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) := by
      have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
      calc _ = ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (Real.log (N : ℝ) * (N : ℝ)) * (1 / (4 * (b : ℝ) * (SCALE : ℝ))) := by ring
        _ ≤ ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (modeVolumeX .linear (N : ℝ) * (2 * (b : ℝ))) * (1 / (4 * (b : ℝ) * (SCALE : ℝ))) := by gcongr
        _ = ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) := by
            field_simp [hb_pos.ne', hS.ne']; ring
    have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
    have hcomb1 :
        (1 / 2 : ℝ) * (∑ j4 ∈ Finset.Icc (z4 + 1) y4, (if j4 ≤ cLim4 then ((SCALE : ℝ) - 1) / ((SCALE : ℝ) - 2) else 1) * ∑ k4 ∈ Finset.Icc (y4 + 1) lastR4, cellTriples j4 k4) +
        (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, cellTriples j4 k4) ≤
        ((N : ℝ) * Real.exp (2 * Δ)) *
          ((1 / 2 : ℝ) * ((1 / (2 * (b : ℝ))) * (((foldRes.2.1 + foldRes.2.2 : ℤ) : ℝ) / (SCALE : ℝ))) +
            (foldRes.1 : ℝ) / (2 * (SCALE : ℝ) ^ 3)) +
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((N : ℝ) * (1 / (4 * (b : ℝ) * (SCALE : ℝ)))) := by
      have hmul_e := mul_le_mul_of_nonneg_left hhalf_edge hsp_nn
      rw [← mul_assoc, mul_comm ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) (1 / 2 : ℝ), mul_assoc] at hmul_e
      have hmul_eg := mul_le_mul_of_nonneg_left hedge hsp_nn
      have hmul_u : ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
          (∑ j4 ∈ Finset.Icc (z4 + 1) y4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) +
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
          (∑ j4 ∈ Finset.Icc (y4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) =
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) *
          (∑ j4 ∈ Finset.Icc (z4 + 1) maxJ4, ∑ k4 ∈ Finset.Icc j4 lastR4, if (j4 - 1) * h4 + 2 * ((k4 - 1) * h4) = b then cellTriples j4 k4 else 0) := by
        rw [← mul_add, hedge_union]
      rw [mul_add, ← mul_assoc ((N : ℝ) * Real.exp (2 * Δ)) (1 / 2 : ℝ),
        mul_comm ((N : ℝ) * Real.exp (2 * Δ)) (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
      linarith only [hone_split, hzero_split, hmul_u, hmul_e, hmul_eg]
    have hstep := mul_le_mul_of_nonneg_left (hIntDist_le_cells.trans (mul_le_mul_of_nonneg_left hcomb1 hMsw_nn)) hlogN_nn
    have hmp := mul_le_mul_of_nonneg_left hmain_part hMsw_nn
    have hep := mul_le_mul_of_nonneg_left hedge_part hMsw_nn
    linarith only [hstep, hmp, hep]
  -- Final assembly: combine `hIntDist_bd`, `hRep_bd`, `hRamp_bd`, `repeats10 ≥ 1`, and `gs.expTwoDeltaHi`!
  have hrep10_ge1 : (1 : ℝ) / (SCALE : ℝ) ≤ (repeats10 : ℝ) / (SCALE : ℝ) := by
    have hrep_ge : 1 ≤ repeats10 := by
      dsimp [repeats10]
      have hpos : (0 : ℤ) < 6 * (b : ℤ) := by omega
      have hcd := le_ceilDiv_real (6 * (b : ℤ)) (by unfold SCALE; decide : (0 : ℤ) < SCALE - 1)
      have hposR : (0 : ℝ) < ((6 * (b : ℤ) : ℤ) : ℝ) / (((SCALE - 1 : ℤ) : ℝ)) := by
        apply div_pos (by exact_mod_cast hpos); unfold SCALE; norm_num
      have : (0 : ℝ) < (ceilDiv (6 * (b : ℤ)) (SCALE - 1) : ℝ) := lt_of_lt_of_le hposR hcd
      have hgt0 : (0 : ℤ) < ceilDiv (6 * (b : ℤ)) (SCALE - 1) := by exact_mod_cast this
      omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrep_ge) hS.le
  have h1_le_exp2 : (1 : ℝ) ≤ Real.exp (2 * Δ) := Real.one_le_exp (by positivity)
  have hrep_tot :
      M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (SCALE : ℝ)) ≤
      M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * ((repeats10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
    have hsp_nn : 0 ≤ (SCALE : ℝ) / ((SCALE : ℝ) - 2) := div_nonneg hS.le (by unfold SCALE; norm_num)
    have hX_nn : 0 ≤ modeVolumeX .linear (N : ℝ) := by unfold modeVolumeX modeNormConst; positivity
    calc _ ≤ M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * ((repeats10 : ℝ) / (SCALE : ℝ)) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg hMsw_nn hsp_nn) hX_nn) ((by positivity : (0 : ℝ) ≤ 1 / (SCALE : ℝ)).trans hrep10_ge1)) h1_le_exp2
  have htot1 :
      Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S_sw ≤
      M_sw * modeVolumeX .linear (N : ℝ) *
        ((centre10 : ℝ) / (SCALE : ℝ) +
          ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ))) *
        Real.exp (2 * Δ) := by
    rw [hsplit_prin, mul_add, mul_add]
    have hcast : (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ)) = (strips10 : ℝ) / (SCALE : ℝ) + (repeats10 : ℝ) / (SCALE : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hrhs :
        M_sw * modeVolumeX .linear (N : ℝ) *
          ((centre10 : ℝ) / (SCALE : ℝ) + ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * ((strips10 : ℝ) / (SCALE : ℝ) + (repeats10 : ℝ) / (SCALE : ℝ))) *
          Real.exp (2 * Δ) =
        M_sw * modeVolumeX .linear (N : ℝ) * ((centre10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) +
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * ((strips10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) +
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * ((repeats10 : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by ring
    have hhalf_rep :
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) +
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (2 * (SCALE : ℝ))) =
        M_sw * ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * modeVolumeX .linear (N : ℝ) * (1 / (SCALE : ℝ)) := by ring
    rw [hrhs]
    linarith only [hIntDist_bd, hRep_bd, hRamp_bd, hrep_tot, hhalf_rep]
  -- Apply `ceilDiv` on `(strips10 + repeats10) * SCALE / (SCALE - 2)` and `* gs.expTwoDeltaHi / SCALE`!
  have hcd_sp :
      ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ)) ≤
      (ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2) : ℝ) / (SCALE : ℝ) := by
    have hcd := div_le_div_of_nonneg_right
      (le_ceilDiv_real ((strips10 + repeats10) * SCALE) (by unfold SCALE; decide : (0 : ℤ) < SCALE - 2)) hS.le
    have hrew : (((strips10 + repeats10) * SCALE : ℤ) : ℝ) / (((SCALE - 2 : ℤ) : ℝ)) / (SCALE : ℝ) =
        ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ)) := by
      push_cast; field_simp [hS.ne', (by unfold SCALE; norm_num : (SCALE : ℝ) - 2 ≠ 0)]
    exact hrew.symm.le.trans hcd
  have hsum_nn : 0 ≤ (centre10 : ℝ) / (SCALE : ℝ) + (ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2) : ℝ) / (SCALE : ℝ) := by
    have hc_nn : 0 ≤ centre10 := by
      dsimp [centre10, zeroMed]
      have hd30_pos : (0 : ℤ) < d30 := by dsimp [d30]; positivity
      exact add_nonneg (ceilDiv_nonneg_local (mul_nonneg (Int.natCast_nonneg _) houter.1) hd30_pos)
        (ceilDiv_nonneg_local (add_nonneg houter.2.1 houter.2.2.1) (by decide))
    have hs_nn : 0 ≤ strips10 + repeats10 := by
      have hstr_nn : 0 ≤ strips10 := by
        have h1 : 0 ≤ stripsS := by
          -- from `hRamp_bd`'s fold or direct positivity
          have hf : ∀ (ws : List CoarseWindowU) (acc : ℤ), (∀ w ∈ ws, w ∈ wins) → 0 ≤ acc →
              0 ≤ ws.foldl (fun acc w =>
                let st0 := harmonicsHiU (w.sLoU - 1000) w.sLoU
                let stF := if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then st0 + harmonicsHiU w.sHiU (w.sHiU + 1000) else st0
                let qm := harmonicsHiU w.qLoU w.qHiU
                let facHi := (GridI.ofRatParts 1 w.facDen).hi
                acc + ceilDiv (facHi * ceilDiv (qm * stF) SCALE) SCALE) acc := by
            intro ws; induction ws with
            | nil => intro acc _ h; exact h
            | cons w tl ih =>
              intro acc hsub hacc
              have hw_in' : w ∈ wins := hsub w (List.mem_cons_self ..)
              have hw_sLe' : w.sLoU ≤ w.sHiU := hsLe w hw_in'
              obtain ⟨hfd, _, _, _, _, _, _, hqLo6, hqRat, _, _, _, _, hsLo30, hsRat, _⟩ := hw_props.2 w hw_in'
              have hq1 := (sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH hqLo6 hqRat).1
              have hs0 := (sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH (by omega : 6000000 ≤ w.sLoU - 1000) (by omega : w.sLoU < 2 ^ 20 * (w.sLoU - 1000))).1
              have hs1 := (sum_inv_primes_Ioc_le_harmonicsHiU_any hGRH (by omega : 6000000 ≤ w.sHiU) (by omega : w.sHiU + 1000 < 2 ^ 20 * w.sHiU)).1
              have hfac_nn : 0 ≤ (GridI.ofRatParts 1 w.facDen).hi :=
                nonneg_of_div_scale_nonneg ((by positivity : (0 : ℝ) ≤ (1 : ℝ) / (w.facDen : ℝ)).trans (by simpa using (GridI.ofRatParts_mem 1 hfd).2))
              have hstF : 0 ≤ (if Nat.ble (w.sHiU + 1) (topBU - w.qLoU - w.rLoU) then harmonicsHiU (w.sLoU - 1000) w.sLoU + harmonicsHiU w.sHiU (w.sHiU + 1000) else harmonicsHiU (w.sLoU - 1000) w.sLoU) := by
                split_ifs <;> omega
              exact ih _ (fun w' hw' => hsub w' (List.mem_cons_of_mem w hw'))
                (add_nonneg hacc (ceilDiv_nonneg_local (mul_nonneg hfac_nn (ceilDiv_nonneg_local (mul_nonneg hq1 hstF) hS_posZ)) hS_posZ))
          exact hf wins 0 (fun _ h => h) le_rfl
        have hpm_nn : 0 ≤ pMomCeil10 (yBin * step) :=
          nonneg_of_div_scale_nonneg ((by positivity : (0 : ℝ) ≤ 1 / (2 * ((yBin * step : ℕ) : ℝ))).trans (pMomCeil10_ge_inv_two _ (by omega)))
        exact ceilDiv_nonneg_local (mul_nonneg (mul_nonneg h1 (Int.natCast_nonneg _)) hpm_nn) hS_posZ
      have hr_nn : 0 ≤ repeats10 := ceilDiv_nonneg_local (Int.natCast_nonneg _) (by unfold SCALE; decide)
      omega
    have hcd_nn : 0 ≤ ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2) :=
      ceilDiv_nonneg_local (mul_nonneg hs_nn hS_posZ.le) (by unfold SCALE; decide)
    exact add_nonneg (div_nonneg (by exact_mod_cast hc_nn) hS.le) (div_nonneg (by exact_mod_cast hcd_nn) hS.le)
  have hfin_cd :
      ((centre10 : ℝ) / (SCALE : ℝ) + ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ))) * Real.exp (2 * Δ) ≤
      (ceilDiv ((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi) SCALE : ℝ) / (SCALE : ℝ) := by
    have hcd := div_le_div_of_nonneg_right
      (le_ceilDiv_real ((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi) hS_posZ) hS.le
    have hrew : (((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
        ((centre10 : ℝ) / (SCALE : ℝ) + (ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2) : ℝ) / (SCALE : ℝ)) * ((gs.expTwoDeltaHi : ℝ) / (SCALE : ℝ)) := by
      push_cast; ring
    have h1 := mul_le_mul (add_le_add le_rfl hcd_sp) hexp2Δ_bd (Real.exp_pos _).le hsum_nn
    exact h1.trans (hrew.symm.le.trans hcd)
  have hX_nn : 0 ≤ modeVolumeX .linear (N : ℝ) := by unfold modeVolumeX modeNormConst; positivity
  calc Real.log (N : ℝ) * coarseWindowPrincipalSum N wins S_sw
      ≤ M_sw * modeVolumeX .linear (N : ℝ) *
          (((centre10 : ℝ) / (SCALE : ℝ) + ((SCALE : ℝ) / ((SCALE : ℝ) - 2)) * (((strips10 + repeats10 : ℤ) : ℝ) / (SCALE : ℝ))) * Real.exp (2 * Δ)) :=
        htot1.trans_eq (by ring)
    _ ≤ M_sw * modeVolumeX .linear (N : ℝ) *
          ((ceilDiv ((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi) SCALE : ℝ) / (SCALE : ℝ)) :=
        mul_le_mul_of_nonneg_left hfin_cd (mul_nonneg hMsw_nn hX_nn)
    _ = ((ceilDiv ((centre10 + ceilDiv ((strips10 + repeats10) * SCALE) (SCALE - 2)) * gs.expTwoDeltaHi) SCALE : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX .linear (N : ℝ) * M_sw) := by ring

end BuchstabSwitchingK2.FiniteSlabs

