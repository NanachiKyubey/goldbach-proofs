import Goldbach.DoubleSieve2Defs
import Goldbach.DoubleSieveProfileEnvelope

/-! # Double sieve 2 · A2w: `ds2_R_envelope` (Lemma W2) and the Abel summation against the profile

`DoubleSieveProfileEnvelope` with `DS2Params`, `ds2R`, `ds2Rho`, `ds2StepR`: the stage-1 step envelope for
every prefix length (`DsA1.prefix_envelope`, generic in the prime-side parameters and imported unchanged) and
the Abel summation against the profile `ρ` (`ds2_rho_regular`: `ρ(Y) = 0`, total variation `≤ C₁`) give
`2 C₁ x^ε x/B ≤ x^{2ε} x/B`. The summation lemma `profile_diff_le` is stated once for any prefix bound `E`
and is reused for the low arcs (`DoubleSieve2WholeLow`). The whole `R = R₂ + R₅` is treated at once: only the
conclusion of `ds2_rho_regular` is used. -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace DoubleSieve2Whole

open DsA1 (abel_range sum_Icc_one_eq')

/-- Abel summation against the profile: a bound `E` for the prefix sums of `unitDensity d - model R₀` at
`α`, uniform in the prefix length `N ≤ Y`, bounds `F_R(α) - St_d(α)` by `2 C₁ E`. -/
lemma profile_diff_le {τ : DSTable} {X : ℕ} (p : DS2Params) {Cρ : ℝ}
    (hρn : ∀ n : ℕ, 0 ≤ ds2Rho τ X n ∧ ds2Rho τ X n ≤ Cρ ∧
      (ds2Rho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X))
    (hρv : (∑ n ∈ Icc 1 (Y X), |ds2Rho τ X (n + 1) - ds2Rho τ X n|) ≤ Cρ)
    (hX : 1 ≤ X) (d : ℕ) (α : ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hpre : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
      ‖expSum (unitDensity d) N α - expSum (model (srR₀ X p.primeSide)) N α‖ ≤ E) :
    ‖ds2RWhole τ X p α - ds2RStep τ X d α‖ ≤ 2 * Cρ * E := by
  set ρ : ℕ → ℂ := fun n => ((ds2Rho τ X n : ℝ) : ℂ) with hρdef
  set a : ℕ → ℂ := fun n => (unitDensity d n - model (srR₀ X p.primeSide) n) * e (n * α)
    with hadef
  -- the difference is a profile-weighted sum
  have hdiff : ds2RWhole τ X p α - ds2RStep τ X d α = ∑ n ∈ Icc 1 (Y X), ρ n * a n := by
    simp only [ds2RWhole, ds2RStep, ds2FR, ds2StepR, ds2StepRk, expSum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [ds2fR, hn, if_true, hρdef, hadef, model]
    push_cast
    ring
  -- prefix sums
  have hA : ∀ n : ℕ, n ≤ Y X → ‖∑ j ∈ range n, a (j + 1)‖ ≤ E := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, sum_range_zero, norm_zero]; exact hE0
    · have e1 : ∑ j ∈ range n, a (j + 1) = expSum (unitDensity d) n α -
          expSum (model (srR₀ X p.primeSide)) n α := by
        rw [← sum_Icc_one_eq' a n]
        simp only [hadef, expSum, ← sum_sub_distrib, sub_mul]
      rw [e1]
      exact hpre n hpos hn
  have hρY : ρ (Y X) = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : ds2Rho τ X (Y X) ≠ 0 := fun h0 => h (by rw [h0]; simp)
    have := ((hρn (Y X)).2.2 h').2
    unfold Y at this
    omega
  have hρ0 : ρ 0 = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : ds2Rho τ X 0 ≠ 0 := fun h0 => h (by rw [h0]; simp)
    have := ((hρn 0).2.2 h').1
    omega
  have hvar : ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ ≤ 2 * Cρ := by
    have h1 : ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ ≤
        ‖ρ 1 - ρ 0‖ + ∑ n ∈ Icc 1 (Y X), ‖ρ (n + 1) - ρ n‖ := by
      have hY1 : 1 ≤ Y X := by unfold Y; omega
      rw [sum_Icc_one_eq' (fun n => ‖ρ (n + 1) - ρ n‖),
        show Y X = (Y X - 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [zero_add]
      have : 0 ≤ ‖ρ (Y X - 1 + 1 + 1) - ρ (Y X - 1 + 1)‖ := norm_nonneg _
      linarith
    have h2 : ∑ n ∈ Icc 1 (Y X), ‖ρ (n + 1) - ρ n‖ =
        ∑ n ∈ Icc 1 (Y X), |ds2Rho τ X (n + 1) - ds2Rho τ X n| := by
      refine sum_congr rfl fun n _ => ?_
      simp only [hρdef]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖ρ 1 - ρ 0‖ ≤ Cρ := by
      rw [hρ0, sub_zero]
      simp only [hρdef, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (hρn 1).1]
      exact (hρn 1).2.1
    rw [h2] at h1
    linarith
  have hsum : ∑ n ∈ Icc 1 (Y X), ρ n * a n = -∑ n ∈ range (Y X),
      (ρ (n + 1) - ρ n) * (∑ j ∈ range n, a (j + 1)) := by
    rw [sum_Icc_one_eq' (fun n => ρ n * a n), abel_range ρ a, hρY, zero_mul, zero_sub]
  rw [hdiff, hsum, norm_neg]
  calc ‖∑ n ∈ range (Y X), (ρ (n + 1) - ρ n) * ∑ j ∈ range n, a (j + 1)‖ ≤
        ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ * E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA n (mem_range.mp hn).le) (norm_nonneg _)
    _ = (∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖) * E := by rw [sum_mul]
    _ ≤ (2 * Cρ) * E := mul_le_mul_of_nonneg_right hvar hE0

end DoubleSieve2Whole

open DoubleSieve2Whole

/-- Lemma W2: one envelope `x^{2ε} x/B` for every step on the upper arcs, from the regularity of the profile
of `R = R₂ + R₅`. -/
theorem ds2_R_envelope_of (hReg : ds2_rho_regular) : ds2_R_envelope := by
  intro τ hτ p
  obtain ⟨Cρ, hCρ, hρ⟩ := hReg
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
  obtain ⟨Xe, hXe, hEnv⟩ := DsA1.prefix_envelope p.primeSide
  have hε := eps_pos p.primeSide
  obtain ⟨Xb, -, hBudget⟩ := ps_log_budget_of (2 * Cρ) (srEps p.primeSide) 0 hε
  refine ⟨max Xe (max Xρ Xb), hXe.trans (le_max_left _ _), fun X hX k hk hB d hd hdX => ?_⟩
  have hXe' : Xe ≤ X := (le_max_left _ _).trans hX
  have hXρ' : Xρ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXb' : Xb ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  obtain ⟨hρn, hρv⟩ := hρX X hXρ'
  set E := srEnvelope X p.primeSide k
  have hBpos : 0 < B_k X k := (Real.rpow_pos_of_pos hx _).trans_le hB
  have hE0 : 0 ≤ E := by unfold E srEnvelope; positivity
  have hdiff := profile_diff_le p hρn hρv hX1 d (α_k X k) hE0
    (fun N hN hNY => hEnv X hXe' k hk hB d hd hdX N hN hNY)
  have hbudget : 2 * Cρ ≤ x X ^ srEps p.primeSide := by
    simpa [abs_of_pos hCρ] using hBudget X hXb'
  calc _ ≤ 2 * Cρ * E := hdiff
    _ ≤ x X ^ srEps p.primeSide * E := mul_le_mul_of_nonneg_right hbudget hE0
    _ = x X ^ (2 * srEps p.primeSide) * (x X / B_k X k) := by
        unfold E srEnvelope
        rw [← mul_assoc, ← Real.rpow_add hx, two_mul]

end

end Goldbach
