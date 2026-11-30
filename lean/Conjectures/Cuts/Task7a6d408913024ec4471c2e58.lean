import Mathlib
import Conjectures.TwinPrimes.SpectralComparison

/-!
Zero-sum tail estimate for the first-integrated explicit formula.

The sum over the nontrivial zeros with `x < |Im| <= x^2` of
`m_ρ (x^(ρ+1) - y^(ρ+1)) / (ρ (ρ+1))` is bounded by `C x (log x)^2` for `y <= x < 2y`,
using only the local Jensen zero count of `Conjectures.TwinPrimes.SpectralComparison`
(`SpectralMod4.jensen_ball_zero_count`: a ball of radius `3` about `2 + it` holds at most
`CJ * log (2 + |t|)` zeros of `(s - 1) ζ(s)`, counted with multiplicity), the pointwise bound
`|x^(ρ+1) - y^(ρ+1)| <= 2 x^2` in the critical strip, and `|ρ (ρ+1)| >= |Im ρ|^2`.

Adapted from `Conjectures.TwinPrimes.SpectralComparison` (Jensen zero count, Part 4A).
-/

open Complex Real Filter Topology
open scoped BigOperators

namespace Conjectures.Cuts.Task7a6d408913024ec4471c2e58_aux

lemma differentiable_zetaExt : Differentiable ℂ SpectralMod4.zetaExt :=
  SpectralMod3.differentiable_zetaExt

lemma zetaExt_two :
    ∀ t : ℝ, (1 / 4 : ℝ) ≤ ‖SpectralMod4.zetaExt ((2 : ℂ) + Complex.I * (t : ℂ))‖ :=
  SpectralMod3.norm_zetaExt_two_add_I_ge

/-- The total multiplicity of the zeros of `ζ` in a horizontal band of height one inside the
critical strip is at most `CJ * log (2 + |t|)`. -/
lemma band_sum_le (CJ : ℝ)
    (hJ : ∀ t : ℝ, (∑ᶠ u : ℂ, (MeromorphicOn.divisor SpectralMod4.zetaExt
        (Metric.closedBall ((2 : ℂ) + Complex.I * (t : ℂ)) 3) u : ℝ)) ≤ CJ * Real.log (2 + |t|))
    (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1 ∧ riemannZeta z = 0) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) ≤ CJ * Real.log (2 + |t|) := by
  classical
  set B := Metric.closedBall ((2 : ℂ) + Complex.I * (t : ℂ)) 3
  have hmem : ∀ z ∈ S, z ∈ B := by
    intro z hz
    have hre0 := (hS z hz).1
    have hre1 := (hS z hz).2.1
    have him := (hS z hz).2.2.1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖z - ((2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 2 ≤ 9 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (z - ((2 : ℂ) + Complex.I * (t : ℂ))).re = z.re - 2 := by simp
      have h2 : (z - ((2 : ℂ) + Complex.I * (t : ℂ))).im = z.im - t := by simp
      rw [h1, h2]
      have hA : (z.re - 2) ^ 2 ≤ 4 := by nlinarith
      have hB : (z.im - t) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]
        exact him
      nlinarith
    nlinarith [norm_nonneg (z - ((2 : ℂ) + Complex.I * (t : ℂ)))]
  have hdiv : ∀ u : ℂ, MeromorphicOn.divisor SpectralMod4.zetaExt B u =
      if u ∈ B then (analyticOrderNatAt SpectralMod4.zetaExt u : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ B
    · rw [if_pos hu, SpectralMod4.divisor_zetaExt_eq_analyticOrderNatAt differentiable_zetaExt hu]
    · rw [if_neg hu, MeromorphicOn.divisor_def]
      simp [hu]
  have hne1 : ∀ z ∈ S, z ≠ 1 := by
    intro z hz h1
    have h := (hS z hz).2.1
    rw [h1] at h
    simp at h
  have hord : ∀ z ∈ S,
      analyticOrderNatAt SpectralMod4.zetaExt z = analyticOrderNatAt riemannZeta z :=
    fun z hz => SpectralMod4.analyticOrderNatAt_zetaExt_eq_riemannZeta (hne1 z hz)
  have hpos : ∀ z ∈ S, 0 < analyticOrderNatAt riemannZeta z := by
    intro z hz
    have hz0 := (hS z hz).2.2.2
    have hzext : SpectralMod4.zetaExt z = 0 := by
      simp [SpectralMod4.zetaExt, hne1 z hz, hz0]
    have h1 := (SpectralMod4.zetaExt_eq_zero_iff_analyticOrderNatAt_pos
      differentiable_zetaExt).mp hzext
    rwa [hord z hz] at h1
  have hfin : (MeromorphicOn.divisor SpectralMod4.zetaExt B).support.Finite :=
    (MeromorphicOn.divisor SpectralMod4.zetaExt B).finiteSupport (isCompact_closedBall _ _)
  have hsub : S ⊆ hfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support, hdiv z, if_pos (hmem z hz), hord z hz]
    have h1 := hpos z hz
    omega
  have hnn : ∀ u ∈ hfin.toFinset, (0 : ℝ) ≤ (MeromorphicOn.divisor SpectralMod4.zetaExt B u) := by
    intro u _
    rw [hdiv u]
    split_ifs
    · exact Nat.cast_nonneg _
    · norm_num
  have hconv : ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) =
      ∑ z ∈ S, (MeromorphicOn.divisor SpectralMod4.zetaExt B z : ℝ) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [hdiv z, if_pos (hmem z hz), hord z hz]
    simp
  calc ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)
      = ∑ z ∈ S, (MeromorphicOn.divisor SpectralMod4.zetaExt B z : ℝ) := hconv
    _ ≤ ∑ u ∈ hfin.toFinset, (MeromorphicOn.divisor SpectralMod4.zetaExt B u : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro u hu _
        exact hnn u hu
    _ = ∑ᶠ u : ℂ, (MeromorphicOn.divisor SpectralMod4.zetaExt B u : ℝ) := by
        refine (finsum_eq_sum_of_support_subset _ ?_).symm
        intro u hu
        rw [Function.mem_support] at hu
        refine hfin.mem_toFinset.mpr ?_
        rw [Function.mem_support]
        intro h0
        exact hu (by simp [h0])
    _ ≤ CJ * Real.log (2 + |t|) := hJ t

/-- `log (1 + 1/x) >= 1/(x+1)`. -/
lemma log_one_add_lower (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ≤ Real.log (1 + 1 / x) := by
  have h1 : (0 : ℝ) < 1 + 1 / x := by positivity
  have h2 : (0 : ℝ) < 1 / (1 + 1 / x) := by positivity
  have h3 := Real.log_le_sub_one_of_pos h2
  rw [Real.log_div one_ne_zero h1.ne', Real.log_one] at h3
  have h4 : 1 - 1 / (1 + 1 / x) ≤ Real.log (1 + 1 / x) := by linarith
  have h5 : 1 - 1 / (1 + 1 / x) = 1 / (x + 1) := by
    calc 1 - 1 / (1 + 1 / x) = (1 + 1 / x) / (1 + 1 / x) - 1 / (1 + 1 / x) := by
          rw [div_self h1.ne']
      _ = ((1 + 1 / x) - 1) / (1 + 1 / x) := by rw [div_sub_div_same]
      _ = (1 / x) / (1 + 1 / x) := by ring
      _ = 1 / (x * (1 + 1 / x)) := by rw [div_div]
      _ = 1 / (x + 1) := by
          have hx1 : x * (1 + 1 / x) = x + 1 := by
            rw [mul_add, mul_one, mul_one_div, div_self hx.ne']
          rw [hx1]
  linarith

/-- `log n / n <= (log (n+1))^2 - (log n)^2` for `n >= 1`. -/
lemma log_div_le_sq_sub (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hstep : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
    have hq : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
      rw [add_div, div_self hx0.ne']
    rw [← Real.log_div (by linarith) hx0.ne', hq]
  have hlow : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    rw [hstep]
    exact log_one_add_lower _ hx0
  have hup : 2 * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) + Real.log (n : ℝ) := by
    have hmono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hx0 (by linarith)
    linarith
  have hrec : 1 / (n : ℝ) ≤ 2 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ hx0 (by linarith)]
    linarith
  have hmain : Real.log (n : ℝ) / (n : ℝ) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) *
        (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) := by
    calc Real.log (n : ℝ) / (n : ℝ) = (1 / (n : ℝ)) * Real.log (n : ℝ) := by ring
      _ ≤ (2 / ((n : ℝ) + 1)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hrec hlog0
      _ = (1 / ((n : ℝ) + 1)) * (2 * Real.log (n : ℝ)) := by ring
      _ ≤ (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hlow (by linarith)
      _ ≤ (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) *
            (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hup (by linarith [hlow])
  have hring : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) *
      (Real.log ((n : ℝ) + 1) + Real.log (n : ℝ)) =
      (Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2 := by ring
  linarith

/-- Harmonic-logarithmic sum bound: `∑_{1 <= n <= N} log n / n <= (log (N+1))^2`. -/
lemma sum_log_div_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log ((N : ℝ) + 1)) ^ 2 := by
  induction N with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h0]
    simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hkey := log_div_le_sq_sub (N + 1) (by omega)
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hkey ⊢
    linarith

/-- `log (2 + n) <= 3 log n` for `n >= 2`. -/
lemma log_two_add_le (n : ℕ) (hn : 2 ≤ n) : Real.log (2 + (n : ℝ)) ≤ 3 * Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : Real.log (2 + (n : ℝ)) ≤ Real.log (3 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) hpos.ne'] at h1
  have h2 : Real.log 3 ≤ 2 * Real.log (n : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 2
      norm_num at h
      exact h
    have h5 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    linarith
  linarith

end Conjectures.Cuts.Task7a6d408913024ec4471c2e58_aux

open Conjectures.Cuts.Task7a6d408913024ec4471c2e58_aux

namespace Conjectures.Cuts

theorem Task7a6d408913024ec4471c2e58 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ), (1 : ℕ) ≤ x2 → (2 : ℕ) ^ x2 ≤ x3 →
      x3 < (2 : ℕ) ^ (x2 + (1 : ℕ)) → ∀ (x7 : Finset ℂ),
      (∀ (x8 : ℂ), x8 ∈ x7 ↔ (0 : ℝ) < x8.re ∧ x8.re < (1 : ℝ) ∧ (↑x3 : ℝ) < |x8.im| ∧
        |x8.im| ≤ (↑x3 : ℝ) ^ (2 : ℕ) ∧ riemannZeta x8 = (0 : ℂ)) →
      ‖∑ x9 ∈ x7, (↑(analyticOrderNatAt riemannZeta x9) : ℂ) *
        ((↑(↑x3 : ℝ) : ℂ) ^ (x9 + (1 : ℂ)) -
          (↑((↑(2 : ℕ) : ℝ) ^ x2) : ℂ) ^ (x9 + (1 : ℂ))) /
        (x9 * (x9 + (1 : ℂ)))‖ ≤
      x1 * (↑x3 : ℝ) * Real.log (↑x3 : ℝ) ^ (2 : ℕ) := by
  obtain ⟨C3, _hC3, hF_bound⟩ := SpectralMod3.norm_zetaExt_strip_le
  obtain ⟨CJ, hCJ, hJ⟩ := SpectralMod4.jensen_ball_zero_count
    differentiable_zetaExt zetaExt_two C3 hF_bound 3 (by norm_num) (by norm_num)
  refine ⟨192 * CJ + 1, by linarith, ?_⟩
  intro x2 x3 hx2 hle hlt x7 hx7
  set X : ℝ := (x3 : ℝ)
  set Y : ℝ := ((2 : ℕ) : ℝ) ^ x2
  have hx3ge : 2 ≤ x3 := by
    have h1 : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ x2 := Nat.pow_le_pow_right (by norm_num) hx2
    have h2 : (2 : ℕ) ≤ (2 : ℕ) ^ x2 := by simpa using h1
    omega
  have hYge : (2 : ℝ) ≤ Y := by
    have h1 : ((2 : ℕ) : ℝ) ^ 1 ≤ ((2 : ℕ) : ℝ) ^ x2 :=
      pow_le_pow_right₀ (by norm_num) hx2
    have h2 : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ x2 := by simpa using h1
    exact h2
  have hYX : Y ≤ X := by
    have h1 : ((2 : ℕ) ^ x2 : ℕ) ≤ x3 := hle
    have h2 : ((2 : ℕ) ^ x2 : ℝ) ≤ (x3 : ℝ) := by exact_mod_cast h1
    have h3 : ((2 : ℕ) : ℝ) ^ x2 ≤ (x3 : ℝ) := by simpa only [Nat.cast_pow] using h2
    exact h3
  have hXge2 : (2 : ℝ) ≤ X := le_trans hYge hYX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  have hmem : ∀ z ∈ x7, 0 < z.re ∧ z.re < 1 ∧ X < |z.im| ∧ |z.im| ≤ X ^ 2 ∧
      riemannZeta z = 0 := by
    intro z hz
    have h := (hx7 z).mp hz
    simpa [X] using h
  have hterm : ∀ z ∈ x7,
      ‖(↑(analyticOrderNatAt riemannZeta z) : ℂ) *
        ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
        (z * (z + (1 : ℂ)))‖ ≤
      (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X / |z.im|) := by
    intro z hz
    obtain ⟨hre0, hre1, hg1, hg2, hz0⟩ := hmem z hz
    have hexp : (z + (1 : ℂ)).re = z.re + 1 := by simp
    have hXpow : ‖(↑X : ℂ) ^ (z + (1 : ℂ))‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hexp]
      calc X ^ (z.re + 1) ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X ^ (2 : ℕ) := by rw [Real.rpow_two, sq]
    have hYpow : ‖(↑Y : ℂ) ^ (z + (1 : ℂ))‖ ≤ X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hYpos, hexp]
      calc Y ^ (z.re + 1) ≤ X ^ (z.re + 1) := Real.rpow_le_rpow hYpos.le hYX (by linarith)
        _ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X ^ (2 : ℕ) := by rw [Real.rpow_two, sq]
    have hnum : ‖(↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))‖ ≤ 2 * X ^ 2 := by
      have h := norm_sub_le ((↑X : ℂ) ^ (z + (1 : ℂ))) ((↑Y : ℂ) ^ (z + (1 : ℂ)))
      linarith
    have hden : |z.im| ^ 2 ≤ ‖z * (z + (1 : ℂ))‖ := by
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : |z.im| ≤ ‖z + (1 : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z + (1 : ℂ))
      calc |z.im| ^ 2 = |z.im| * |z.im| := by ring
        _ ≤ ‖z‖ * ‖z + (1 : ℂ)‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg z)
        _ = ‖z * (z + (1 : ℂ))‖ := (norm_mul _ _).symm
    have hgn : 0 < |z.im| := by linarith
    have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta z : ℝ) := Nat.cast_nonneg _
    have hmn : ‖(↑(analyticOrderNatAt riemannZeta z) : ℂ)‖ =
        (analyticOrderNatAt riemannZeta z : ℝ) := by simp
    have hdenpos : 0 < ‖z * (z + (1 : ℂ))‖ := lt_of_lt_of_le (by positivity) hden
    have hq : 2 * X ^ 2 / |z.im| ^ 2 ≤ 2 * X / |z.im| := by
      rw [div_le_div_iff₀ (by positivity) hgn]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * X * |z.im|) (by linarith : 0 ≤ |z.im| - X)]
    rw [norm_div, norm_mul, hmn]
    calc (analyticOrderNatAt riemannZeta z : ℝ) *
          ‖(↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))‖ / ‖z * (z + (1 : ℂ))‖
        ≤ (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X ^ 2) / ‖z * (z + (1 : ℂ))‖ := by
          apply div_le_div_of_nonneg_right _ hdenpos.le
          exact mul_le_mul_of_nonneg_left hnum hm0
      _ ≤ (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X ^ 2) / |z.im| ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X ^ 2 / |z.im| ^ 2) := by ring
      _ ≤ (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X / |z.im|) :=
          mul_le_mul_of_nonneg_left hq hm0
  have hsum : ‖∑ z ∈ x7, (↑(analyticOrderNatAt riemannZeta z) : ℂ) *
        ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
        (z * (z + (1 : ℂ)))‖ ≤
      2 * X * ∑ z ∈ x7, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| := by
    calc ‖∑ z ∈ x7, (↑(analyticOrderNatAt riemannZeta z) : ℂ) *
          ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
          (z * (z + (1 : ℂ)))‖
        ≤ ∑ z ∈ x7, ‖(↑(analyticOrderNatAt riemannZeta z) : ℂ) *
            ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
            (z * (z + (1 : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ x7, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * X / |z.im|) :=
          Finset.sum_le_sum (fun z hz => hterm z hz)
      _ = 2 * X * ∑ z ∈ x7, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          ring
  have hband : ∀ (T : Finset ℂ) (sgn : ℝ), T ⊆ x7 → |sgn| = 1 →
      (∀ z ∈ T, |z.im - sgn * (⌊|z.im|⌋₊ : ℝ)| ≤ 1) →
      ∑ z ∈ T, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| ≤
        3 * CJ * (Real.log (X ^ 2 + 1)) ^ 2 := by
    intro T sgn hT hsgn hkey
    have hkz : ∀ z ∈ T, x3 ≤ ⌊|z.im|⌋₊ := by
      intro z hz
      have hg1 := (hmem z (hT hz)).2.2.1
      have hfl := Nat.lt_floor_add_one |z.im|
      by_contra h
      have h1 : (⌊|z.im|⌋₊ : ℝ) + 1 ≤ (x3 : ℝ) := by
        exact_mod_cast (by omega : ⌊|z.im|⌋₊ + 1 ≤ x3)
      linarith
    have hkz2 : ∀ z ∈ T, ⌊|z.im|⌋₊ ≤ x3 ^ 2 := by
      intro z hz
      have hg2 := (hmem z (hT hz)).2.2.2.1
      have hfl := Nat.floor_le (a := |z.im|) (abs_nonneg _)
      have h1 : (⌊|z.im|⌋₊ : ℝ) ≤ ((x3 ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        linarith
      exact_mod_cast h1
    have hfl : ∀ z ∈ T, (⌊|z.im|⌋₊ : ℝ) ≤ |z.im| :=
      fun z _ => Nat.floor_le (a := |z.im|) (abs_nonneg _)
    have hkpos : ∀ z ∈ T, (0 : ℝ) < (⌊|z.im|⌋₊ : ℝ) := by
      intro z hz
      have h1 : 2 ≤ ⌊|z.im|⌋₊ := le_trans hx3ge (hkz z hz)
      have h2 : (2 : ℝ) ≤ (⌊|z.im|⌋₊ : ℝ) := by exact_mod_cast h1
      linarith
    calc ∑ z ∈ T, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|
        ≤ ∑ z ∈ T, (analyticOrderNatAt riemannZeta z : ℝ) / (⌊|z.im|⌋₊ : ℝ) := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hkpos z hz) (hfl z hz)
      _ = ∑ n ∈ T.image (fun z => ⌊|z.im|⌋₊),
            ∑ z ∈ T.filter (fun z => ⌊|z.im|⌋₊ = n),
              (analyticOrderNatAt riemannZeta z : ℝ) / (⌊|z.im|⌋₊ : ℝ) := by
          have h := Finset.sum_fiberwise_eq_sum_filter T (T.image (fun z => ⌊|z.im|⌋₊))
            (fun z => ⌊|z.im|⌋₊)
            (fun z => (analyticOrderNatAt riemannZeta z : ℝ) / (⌊|z.im|⌋₊ : ℝ))
          rw [Finset.filter_eq_self.mpr (fun z hz => Finset.mem_image_of_mem _ hz)] at h
          exact h.symm
      _ = ∑ n ∈ T.image (fun z => ⌊|z.im|⌋₊),
            ∑ z ∈ T.filter (fun z => ⌊|z.im|⌋₊ = n),
              (analyticOrderNatAt riemannZeta z : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun z hz => ?_))
          rw [(Finset.mem_filter.mp hz).2]
      _ ≤ ∑ n ∈ T.image (fun z => ⌊|z.im|⌋₊),
            (CJ * Real.log (2 + (n : ℝ))) / (n : ℝ) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have habs : |sgn * (n : ℝ)| = (n : ℝ) := by
            rw [abs_mul, hsgn, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hb := band_sum_le CJ hJ (sgn * (n : ℝ))
            (T.filter (fun z => ⌊|z.im|⌋₊ = n)) (by
            intro z hz
            have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
            have hkeq : ⌊|z.im|⌋₊ = n := (Finset.mem_filter.mp hz).2
            obtain ⟨hre0, hre1, _, _, hz0⟩ := hmem z (hT hzT)
            refine ⟨hre0, hre1, ?_, hz0⟩
            have h := hkey z hzT
            rwa [hkeq] at h)
          rwa [habs] at hb
      _ ≤ ∑ n ∈ Finset.Icc x3 (x3 ^ 2), (CJ * Real.log (2 + (n : ℝ))) / (n : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro n hn
            rw [Finset.mem_image] at hn
            obtain ⟨z, hzT, rfl⟩ := hn
            exact Finset.mem_Icc.mpr ⟨hkz z hzT, hkz2 z hzT⟩
          · intro n _ _
            have h1 : 0 ≤ Real.log (2 + (n : ℝ)) := Real.log_nonneg (by linarith)
            exact div_nonneg (mul_nonneg hCJ h1) (Nat.cast_nonneg _)
      _ ≤ 3 * CJ * (Real.log (X ^ 2 + 1)) ^ 2 := by
          calc ∑ n ∈ Finset.Icc x3 (x3 ^ 2), (CJ * Real.log (2 + (n : ℝ))) / (n : ℝ)
              ≤ ∑ n ∈ Finset.Icc x3 (x3 ^ 2), (3 * CJ * Real.log (n : ℝ)) / (n : ℝ) := by
                refine Finset.sum_le_sum (fun n hn => ?_)
                have hn2 : 2 ≤ n := le_trans hx3ge (Finset.mem_Icc.mp hn).1
                have hlog := log_two_add_le n hn2
                apply div_le_div_of_nonneg_right _ (by positivity)
                have h1 : CJ * Real.log (2 + (n : ℝ)) ≤ CJ * (3 * Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlog hCJ
                linarith
            _ ≤ ∑ n ∈ Finset.Icc 1 (x3 ^ 2), (3 * CJ * Real.log (n : ℝ)) / (n : ℝ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
                · intro n hn
                  have h1 := (Finset.mem_Icc.mp hn).1
                  have h2 := (Finset.mem_Icc.mp hn).2
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                · intro n hn _
                  have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                  have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
                  exact div_nonneg (by positivity) (Nat.cast_nonneg _)
            _ = 3 * CJ * ∑ n ∈ Finset.Icc 1 (x3 ^ 2), Real.log (n : ℝ) / (n : ℝ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun n _ => ?_)
                ring
            _ ≤ 3 * CJ * (Real.log (X ^ 2 + 1)) ^ 2 := by
                have h := sum_log_div_le (x3 ^ 2)
                have hcast : ((x3 ^ 2 : ℕ) : ℝ) = X ^ 2 := by
                  have h1 : ((x3 ^ 2 : ℕ) : ℝ) = (x3 : ℝ) ^ 2 := Nat.cast_pow _ _
                  rw [h1]
                rw [hcast] at h
                exact mul_le_mul_of_nonneg_left h (by linarith)
  have htotal : ∑ z ∈ x7, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| ≤
      6 * CJ * (Real.log (X ^ 2 + 1)) ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not x7 (fun z => 0 ≤ z.im)
      (fun z => (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|)
    have hA := hband (x7.filter (fun z => 0 ≤ z.im)) 1 (Finset.filter_subset _ _)
      (by norm_num) (by
        intro z hz
        have hz' : 0 ≤ z.im := (Finset.mem_filter.mp hz).2
        have hfl1 := Nat.floor_le (a := |z.im|) (abs_nonneg _)
        have hfl2 := Nat.lt_floor_add_one |z.im|
        rw [abs_of_nonneg hz'] at hfl1 hfl2
        simp only [one_mul, abs_of_nonneg hz']
        rw [abs_le]
        constructor <;> linarith)
    have hB := hband (x7.filter (fun z => ¬ 0 ≤ z.im)) (-1) (Finset.filter_subset _ _)
      (by norm_num) (by
        intro z hz
        have hz' : ¬ 0 ≤ z.im := (Finset.mem_filter.mp hz).2
        have hfl1 := Nat.floor_le (a := |z.im|) (abs_nonneg _)
        have hfl2 := Nat.lt_floor_add_one |z.im|
        rw [abs_of_neg (lt_of_not_ge hz')] at hfl1 hfl2
        simp only [neg_one_mul, sub_neg_eq_add, abs_of_neg (lt_of_not_ge hz')]
        rw [abs_le]
        constructor <;> linarith)
    linarith
  have hfin : ‖∑ z ∈ x7, (↑(analyticOrderNatAt riemannZeta z) : ℂ) *
        ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
        (z * (z + (1 : ℂ)))‖ ≤ 12 * CJ * X * (Real.log (X ^ 2 + 1)) ^ 2 := by
    calc ‖∑ z ∈ x7, (↑(analyticOrderNatAt riemannZeta z) : ℂ) *
          ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
          (z * (z + (1 : ℂ)))‖
        ≤ 2 * X * ∑ z ∈ x7, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| := hsum
      _ ≤ 2 * X * (6 * CJ * (Real.log (X ^ 2 + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left htotal (by linarith)
      _ = 12 * CJ * X * (Real.log (X ^ 2 + 1)) ^ 2 := by ring
  have hlog : Real.log (X ^ 2 + 1) ≤ 4 * Real.log X := by
    have h1 : X ^ 2 + 1 ≤ 2 * X ^ 2 := by nlinarith
    have h2 : Real.log (X ^ 2 + 1) ≤ Real.log (2 * X ^ 2) := Real.log_le_log (by positivity) h1
    have hlog2 : Real.log (X ^ 2) = 2 * Real.log X := by norm_num [Real.log_pow]
    have hmul : Real.log (2 * X ^ 2) = Real.log 2 + Real.log (X ^ 2) :=
      Real.log_mul (by norm_num) (by positivity)
    have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have h4 : Real.log 2 ≤ 2 * Real.log X := by
      have h5 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hXge2
      linarith
    linarith
  have hlogpos : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogpos2 : 0 ≤ Real.log (X ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg X])
  have hsq : (Real.log (X ^ 2 + 1)) ^ 2 ≤ 16 * (Real.log X) ^ 2 := by
    have h1 : 0 ≤ 4 * Real.log X - Real.log (X ^ 2 + 1) := by linarith
    have h2 : 0 ≤ 4 * Real.log X + Real.log (X ^ 2 + 1) := by linarith
    have h3 : (4 * Real.log X - Real.log (X ^ 2 + 1)) *
        (4 * Real.log X + Real.log (X ^ 2 + 1)) =
        16 * (Real.log X) ^ 2 - (Real.log (X ^ 2 + 1)) ^ 2 := by ring
    have h4 : 0 ≤ 16 * (Real.log X) ^ 2 - (Real.log (X ^ 2 + 1)) ^ 2 := by
      rw [← h3]
      exact mul_nonneg h1 h2
    linarith
  calc ‖∑ z ∈ x7, (↑(analyticOrderNatAt riemannZeta z) : ℂ) *
        ((↑X : ℂ) ^ (z + (1 : ℂ)) - (↑Y : ℂ) ^ (z + (1 : ℂ))) /
        (z * (z + (1 : ℂ)))‖
      ≤ 12 * CJ * X * (Real.log (X ^ 2 + 1)) ^ 2 := hfin
    _ ≤ 12 * CJ * X * (16 * (Real.log X) ^ 2) := by
        have hcjX : 0 ≤ 12 * CJ * X := mul_nonneg (mul_nonneg (by norm_num) hCJ) hXpos.le
        exact mul_le_mul_of_nonneg_left hsq hcjX
    _ ≤ (192 * CJ + 1) * X * (Real.log X) ^ 2 := by
        have h1 : 12 * CJ * X * (16 * (Real.log X) ^ 2) =
            192 * CJ * (X * (Real.log X) ^ 2) := by ring
        rw [h1]
        have h2 : 0 ≤ X * (Real.log X) ^ 2 := by positivity
        linarith

end Conjectures.Cuts
