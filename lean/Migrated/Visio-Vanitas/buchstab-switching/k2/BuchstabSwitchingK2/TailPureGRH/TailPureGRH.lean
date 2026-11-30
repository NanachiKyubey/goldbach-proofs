import BuchstabSwitching.Sieve.LinearSieveBJS
import BuchstabSwitching.External.BuchstabSeries.AdjointEvaluation
import BuchstabSwitchingK2.PureGRHShowcaseK2
import BuchstabSwitchingK2.TailPureGRH.PreSievedRISpecs
import BuchstabSwitchingK2.TailPureGRH.BuchstabQuadrature1p2
import BuchstabSwitchingK2.TailPureGRH.BonferroniPreSievedRI
import BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Pure-GRH Asymptotic Tail Assembly (`TailPureGRH`, `X_tail = 10 ^ 25000`)

Assembles the odd-squarefree 1-step constant-weight (`u = 1/2`) Bochner–Weil smooth pure-GRH ray
`PureGRHSqfreeConstSieveLemmas SmoothExplicitFormula.bochnerKernel (1 / 50) (47 / 10) (10^40) (3 / 2) 95 pureGRHTailRayCert`
at **`X_tail = 10 ^ 25000`** (`log X_tail ≈ 57565`) via a **Two-Stage Bilinear BJS Sieve**:

1. **Closed-form BJS Lyapunov tail bounds** (`C1_bjs_const_le`, `C2_bjs_const_le`) proved directly
   from the odd/even `tauPrimeBJS` recurrence (`≤ 14100` at `ε = 1 / 75`, `≤ 3680` for `ε ≤ 10^{-6}`),
   plus large-`s` Buchstab enclosures (`|buchstabF cBuchstab s - 1| ≤ 11 / 100000`,
   `|1 - buchstabf cBuchstab s| ≤ 11 / 100000` for `s ≥ 13`) from `buchstabSeriesPremise_proved`.
2. **Stage-2 Mertens corollary** (`allLevelsMertensCond_from_ten_pow_28`) and Stieltjes panel bridge
   (`primeRecipPredPanelBound_of_pred1`) deduced directly from the verbatim
   `MertensAndEulerFromCesaro.abs_sum_prime_inv_pred1_Ico_sub_le` hypothesis (`ε₂ = 71 / 100000000`
   above `z₀ = 10 ^ 28`).
3. **General Two-Stage Bilinear Möbius Sieve** (`twoStageLowerSieveSpec`,
   `twoStageUpperSubSieveFamily`) coupling Stage 1 on `[3, z₀)` (`(q1_cut = 11, p_star = 1009, m = 3)`
   Bonferroni + BJS Theorem 6 at `s₀ = 13`, `ε₁ = 1 / 75`, divisor cap `≤ 10 ^ 388` for `L` and
   `≤ 10 ^ 385` for `U`) with Stage 2 on `[z₀, z)` (pure Rosser–Iwaniec `DMinus` / `DPlus` at
   `ε₂ = 71 / 100000000`). Both specs are manifestly squarefree with `|lam d| ≤ 1` (`1_{U₁} 1_{L₂} +
   1_{L₁} 1_{U₂} - 1_{U₁} 1_{U₂} ∈ {-1, 0, 1}`).
4. **Certified 128-panel Stieltjes quadrature** (`panels128Beta11`, `θ_U = 4830 / 10000`,
   `t 0 = 1 / 11`, `β = 90910 / 1000000`, resolving the `Nat.ceil` vs `log z` rounding gap for
   every `N ≥ 10 ^ 25000`), yielding combined `A - (1/2) U` main-term coefficient `≥ 1900 / 10000`
   multiplying `V_N(z)`.
5. **Top-level ray certificate & theorem** (`pureGRHTailRayCert`, `pureGRHTailRayCert_valid`,
   `bochner_sqfree_const_sieveLemmas_of_components`, `chen_above_1e25000_pure_grh_of_components`).
-/

namespace BuchstabSwitchingK2.TailPureGRH

open BuchstabSwitching BuchstabSwitchingK2
open scoped ArithmeticFunction.Omega

noncomputable section

/-! ### Section 1: Closed-Form BJS Tail Bounds & Large-`s` Buchstab Enclosures -/

section ClosedFormBJSBounds

private lemma r_bjs_pos_lt_one {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    0 < kappa2 + (gammaBJS 2 + kappa2) * ε ∧ kappa2 + (gammaBJS 2 + kappa2) * ε < 1 := by
  have hg2_pos : 0 < gammaBJS 2 := by rw [gammaBJS_two]; exact Real.exp_pos _
  have hg2_lt : gammaBJS 2 < (12214028 / 10000000 : ℝ) := by
    rw [gammaBJS_two]; exact exp_one_fifth_lt
  unfold kappa2 at *
  constructor <;> nlinarith

/-- Closed-form odd/even `tauPrimeBJS` upper bounds for `C1_bjs constDecaySeq ε` and
`C2_bjs constDecaySeq ε` for any `0 < ε ≤ 1 / 74`. -/
theorem C1_C2_bjs_const_le_closed {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    let r := kappa2 + (gammaBJS 2 + kappa2) * ε
    let A := 8 * Real.exp 1 / 3 + 2 * (2 + ε) * kappa2
    C1_bjs constDecaySeq ε ≤ (3 + (r + kappa2) * A / (1 - kappa2 ^ 2)) / (1 - r ^ 2) ∧
      C2_bjs constDecaySeq ε ≤ (3 * r + (1 + r * kappa2) * A / (1 - kappa2 ^ 2)) / (1 - r ^ 2) := by
  intro r A
  have hc := validDecaySeq_const
  have hc_nn : ∀ n, 1 ≤ n → 0 ≤ constDecaySeq n := fun n hn => (hc.1 n hn).1.le
  have htp_sum : Summable (tauPrimeBJS constDecaySeq ε) := tauPrimeBJS_summable hε0 hε hc
  have hodd_sum : Summable (fun k : ℕ => tauPrimeBJS constDecaySeq ε (2 * k + 1)) :=
    htp_sum.comp_injective fun _ _ h => by lia
  have heven_sum : Summable (fun k : ℕ => tauPrimeBJS constDecaySeq ε (2 * (k + 1))) :=
    htp_sum.comp_injective fun _ _ h => by lia
  have hk2_pos : 0 < kappa2 := by unfold kappa2; norm_num
  have hk2_lt1 : kappa2 < 1 := by unfold kappa2; norm_num
  have hk2_sq_lt1 : kappa2 ^ 2 < 1 := by unfold kappa2; norm_num
  have hgeom_sq : Summable (fun k : ℕ => (kappa2 ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hk2_sq_lt1
  have hgeom_val : (∑' k : ℕ, (kappa2 ^ 2) ^ k) = (1 - kappa2 ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) hk2_sq_lt1
  set S₁ : ℝ := ∑' k : ℕ, tauPrimeBJS constDecaySeq ε (2 * k + 1)
  set S₂ : ℝ := ∑' k : ℕ, tauPrimeBJS constDecaySeq ε (2 * (k + 1))
  have hrec_even : ∀ k : ℕ,
      tauPrimeBJS constDecaySeq ε (2 * (k + 1)) =
        r * tauPrimeBJS constDecaySeq ε (2 * k + 1) + A * (kappa2 ^ 2) ^ k := by
    intro k
    have h1 : 2 * (k + 1) = (2 * k) + 2 := by ring
    rw [h1, tauPrimeBJS]
    simp only [constDecaySeq, ← pow_mul]
    have hp1 : (9607 / 10000 : ℝ) ^ (2 * k) = (kappa2 ^ 2) ^ k := by
      unfold kappa2; rw [← pow_mul]
    have hp2 : (9607 / 10000 : ℝ) ^ (2 * k + 1) = kappa2 * (kappa2 ^ 2) ^ k := by
      rw [pow_succ, ← pow_mul]; unfold kappa2; ring
    rw [hp1, hp2]
    dsimp [r, A]
    ring
  have hrec_odd : ∀ k : ℕ,
      tauPrimeBJS constDecaySeq ε (2 * (k + 1) + 1) =
        r * tauPrimeBJS constDecaySeq ε (2 * (k + 1)) + (A * kappa2) * (kappa2 ^ 2) ^ k := by
    intro k
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h1, tauPrimeBJS]
    simp only [constDecaySeq]
    have hp1 : (9607 / 10000 : ℝ) ^ (2 * k + 1) = kappa2 * (kappa2 ^ 2) ^ k := by
      rw [pow_succ, ← pow_mul]; unfold kappa2; ring
    have hp2 : (9607 / 10000 : ℝ) ^ (2 * k + 1 + 1) = kappa2 ^ 2 * (kappa2 ^ 2) ^ k := by
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, pow_add, ← pow_mul]; unfold kappa2; ring
    rw [hp1, hp2]
    dsimp [r, A]
    have h22 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [h22]
    ring
  have hS2_eq : S₂ = r * S₁ + A / (1 - kappa2 ^ 2) := by
    dsimp [S₂, S₁]
    have hcongr : (∑' k : ℕ, tauPrimeBJS constDecaySeq ε (2 * (k + 1))) =
        ∑' k : ℕ, (r * tauPrimeBJS constDecaySeq ε (2 * k + 1) + A * (kappa2 ^ 2) ^ k) :=
      tsum_congr hrec_even
    rw [hcongr, (hodd_sum.mul_left r).tsum_add (hgeom_sq.mul_left A), tsum_mul_left, tsum_mul_left,
      hgeom_val, div_eq_mul_inv]
  have hS1_shift : S₁ = 3 + ∑' k : ℕ, tauPrimeBJS constDecaySeq ε (2 * (k + 1) + 1) := by
    dsimp [S₁]
    rw [hodd_sum.tsum_eq_zero_add]
    simp [tauPrimeBJS_one]
  have hS1_eq : S₁ = 3 + r * S₂ + A * kappa2 / (1 - kappa2 ^ 2) := by
    rw [hS1_shift]
    have hcongr : (∑' k : ℕ, tauPrimeBJS constDecaySeq ε (2 * (k + 1) + 1)) =
        ∑' k : ℕ, (r * tauPrimeBJS constDecaySeq ε (2 * (k + 1)) + (A * kappa2) * (kappa2 ^ 2) ^ k) :=
      tsum_congr hrec_odd
    rw [hcongr, (heven_sum.mul_left r).tsum_add (hgeom_sq.mul_left (A * kappa2)),
      tsum_mul_left, tsum_mul_left, hgeom_val, div_eq_mul_inv]
    dsimp [S₂]; ring
  obtain ⟨hr_pos, hr_lt1⟩ := r_bjs_pos_lt_one hε0 hε
  have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hS1_val : S₁ = (3 + (r + kappa2) * A / (1 - kappa2 ^ 2)) / (1 - r ^ 2) := by
    rw [eq_div_iff hden_pos.ne']
    have hsub : S₁ = 3 + r * (r * S₁ + A / (1 - kappa2 ^ 2)) + A * kappa2 / (1 - kappa2 ^ 2) := by
      rw [← hS2_eq]; exact hS1_eq
    linear_combination hsub
  have hS2_val : S₂ = (3 * r + (1 + r * kappa2) * A / (1 - kappa2 ^ 2)) / (1 - r ^ 2) := by
    rw [eq_div_iff hden_pos.ne']
    have hsub : S₂ = r * (3 + r * S₂ + A * kappa2 / (1 - kappa2 ^ 2)) + A / (1 - kappa2 ^ 2) := by
      rw [← hS1_eq]; exact hS2_eq
    linear_combination hsub
  have hC1_le : C1_bjs constDecaySeq ε ≤ S₁ := by
    unfold C1_bjs
    exact (tauBJS_odd_summable hε0 hε hc).tsum_le_tsum
      (fun k => tauBJS_le_tauPrimeBJS hε0 hε hc_nn (2 * k + 1)) hodd_sum
  have hC2_le : C2_bjs constDecaySeq ε ≤ S₂ := by
    unfold C2_bjs
    exact (tauBJS_even_summable hε0 hε hc).tsum_le_tsum
      (fun k => tauBJS_le_tauPrimeBJS hε0 hε hc_nn (2 * (k + 1))) heven_sum
  exact ⟨hC1_le.trans_eq hS1_val, hC2_le.trans_eq hS2_val⟩

/-- Certified rational upper bounds `C1_bjs constDecaySeq (1 / 75) ≤ 14100` and
`C2_bjs constDecaySeq (1 / 75) ≤ 14100`. -/
theorem C1_C2_bjs_const_1_75_le :
    C1_bjs constDecaySeq (1 / 75) ≤ 14100 ∧ C2_bjs constDecaySeq (1 / 75) ≤ 14100 := by
  have hcl := C1_C2_bjs_const_le_closed (ε := 1 / 75) (by norm_num) (by norm_num)
  dsimp only at hcl
  have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := exp_one_lt_d9'
  have hg2 : gammaBJS 2 < (12214028 / 10000000 : ℝ) := by rw [gammaBJS_two]; exact exp_one_fifth_lt
  have hg2_pos : 0 < gammaBJS 2 := by rw [gammaBJS_two]; exact Real.exp_pos _
  set r := kappa2 + (gammaBJS 2 + kappa2) * (1 / 75 : ℝ)
  set A := 8 * Real.exp 1 / 3 + 2 * (2 + (1 / 75 : ℝ)) * kappa2
  have hr_pos : 0 < r := by unfold r kappa2; linarith
  have hr_ub : r ≤ (9898 / 10000 : ℝ) := by unfold r kappa2; linarith
  have hA_pos : 0 < A := by unfold A kappa2; have := Real.exp_pos 1; linarith
  have hA_ub : A ≤ (1112 / 100 : ℝ) := by unfold A kappa2; linarith
  have hden_lb : (1 - (9898 / 10000 : ℝ) ^ 2) ≤ 1 - r ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 - (9898 / 10000 : ℝ) ^ 2 := by norm_num
  have hk2_eq : kappa2 = 9607 / 10000 := rfl
  constructor
  · refine hcl.1.trans ?_
    have hnum_le : 3 + (r + kappa2) * A / (1 - kappa2 ^ 2) ≤
        3 + ((9898 / 10000 : ℝ) + 9607 / 10000) * (1112 / 100) / (1 - (9607 / 10000) ^ 2) := by
      rw [hk2_eq]
      have hmul : (r + 9607 / 10000) * A ≤ (9898 / 10000 + 9607 / 10000) * (1112 / 100) :=
        mul_le_mul (by linarith) hA_ub hA_pos.le (by norm_num)
      have hdiv : (r + 9607 / 10000) * A / (1 - (9607 / 10000 : ℝ) ^ 2) ≤
          (9898 / 10000 + 9607 / 10000) * (1112 / 100) / (1 - (9607 / 10000 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      linarith
    have h1 := div_le_div₀ (by norm_num) hnum_le hden_pos hden_lb
    refine h1.trans (by norm_num)
  · refine hcl.2.trans ?_
    have hnum_le : 3 * r + (1 + r * kappa2) * A / (1 - kappa2 ^ 2) ≤
        3 * (9898 / 10000 : ℝ) +
          (1 + (9898 / 10000) * (9607 / 10000)) * (1112 / 100) / (1 - (9607 / 10000) ^ 2) := by
      rw [hk2_eq]
      have hrk : r * (9607 / 10000 : ℝ) ≤ (9898 / 10000) * (9607 / 10000) := by nlinarith
      have hmul : (1 + r * (9607 / 10000)) * A ≤
          (1 + (9898 / 10000) * (9607 / 10000)) * (1112 / 100) :=
        mul_le_mul (by linarith) hA_ub hA_pos.le (by norm_num)
      have hdiv : (1 + r * (9607 / 10000)) * A / (1 - (9607 / 10000 : ℝ) ^ 2) ≤
          (1 + (9898 / 10000) * (9607 / 10000)) * (1112 / 100) / (1 - (9607 / 10000 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      linarith
    have h1 := div_le_div₀ (by norm_num) hnum_le hden_pos hden_lb
    refine h1.trans (by norm_num)

/-- Certified rational upper bounds `C1_bjs constDecaySeq ε ≤ 3680` and
`C2_bjs constDecaySeq ε ≤ 3680` for all `0 < ε ≤ 1 / 1000000`. -/
theorem C1_C2_bjs_const_tiny_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000000) :
    C1_bjs constDecaySeq ε ≤ 3680 ∧ C2_bjs constDecaySeq ε ≤ 3680 := by
  have hcl := C1_C2_bjs_const_le_closed hε0 (hε.trans (by norm_num))
  dsimp only at hcl
  have he1 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := exp_one_lt_d9'
  have hg2 : gammaBJS 2 < (12214028 / 10000000 : ℝ) := by rw [gammaBJS_two]; exact exp_one_fifth_lt
  have hg2_pos : 0 < gammaBJS 2 := by rw [gammaBJS_two]; exact Real.exp_pos _
  set r := kappa2 + (gammaBJS 2 + kappa2) * ε
  set A := 8 * Real.exp 1 / 3 + 2 * (2 + ε) * kappa2
  have hr_pos : 0 < r := by unfold r kappa2; nlinarith
  have hr_ub : r ≤ (96071 / 100000 : ℝ) := by unfold r kappa2; nlinarith
  have hA_pos : 0 < A := by unfold A kappa2; have := Real.exp_pos 1; nlinarith
  have hA_ub : A ≤ (1110 / 100 : ℝ) := by unfold A kappa2; nlinarith
  have hden_lb : (1 - (96071 / 100000 : ℝ) ^ 2) ≤ 1 - r ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 - (96071 / 100000 : ℝ) ^ 2 := by norm_num
  have hk2_eq : kappa2 = 9607 / 10000 := rfl
  constructor
  · refine hcl.1.trans ?_
    have hnum_le : 3 + (r + kappa2) * A / (1 - kappa2 ^ 2) ≤
        3 + ((96071 / 100000 : ℝ) + 9607 / 10000) * (1110 / 100) / (1 - (9607 / 10000) ^ 2) := by
      rw [hk2_eq]
      have hmul : (r + 9607 / 10000) * A ≤ (96071 / 100000 + 9607 / 10000) * (1110 / 100) :=
        mul_le_mul (by linarith) hA_ub hA_pos.le (by norm_num)
      have hdiv : (r + 9607 / 10000) * A / (1 - (9607 / 10000 : ℝ) ^ 2) ≤
          (96071 / 100000 + 9607 / 10000) * (1110 / 100) / (1 - (9607 / 10000 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      linarith
    have h1 := div_le_div₀ (by norm_num) hnum_le hden_pos hden_lb
    refine h1.trans (by norm_num)
  · refine hcl.2.trans ?_
    have hnum_le : 3 * r + (1 + r * kappa2) * A / (1 - kappa2 ^ 2) ≤
        3 * (96071 / 100000 : ℝ) +
          (1 + (96071 / 100000) * (9607 / 10000)) * (1110 / 100) / (1 - (9607 / 10000) ^ 2) := by
      rw [hk2_eq]
      have hrk : r * (9607 / 10000 : ℝ) ≤ (96071 / 100000) * (9607 / 10000) := by nlinarith
      have hmul : (1 + r * (9607 / 10000)) * A ≤
          (1 + (96071 / 100000) * (9607 / 10000)) * (1110 / 100) :=
        mul_le_mul (by linarith) hA_ub hA_pos.le (by norm_num)
      have hdiv : (1 + r * (9607 / 10000)) * A / (1 - (9607 / 10000 : ℝ) ^ 2) ≤
          (1 + (96071 / 100000) * (9607 / 10000)) * (1110 / 100) / (1 - (9607 / 10000 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      linarith
    have h1 := div_le_div₀ (by norm_num) hnum_le hden_pos hden_lb
    refine h1.trans (by norm_num)

/-- Explicit upper bound `Real.exp 2 * h_bjs s ≤ 39 / 10000000` for `s ≥ 13`. -/
theorem exp_two_mul_h_bjs_le_of_ge_13 {s : ℝ} (hs : 13 ≤ s) :
    Real.exp 2 * h_bjs s ≤ 39 / 10000000 := by
  have hs3 : 3 ≤ s := by linarith
  rw [h_bjs_of_three_le hs3]
  have h1 : Real.exp 2 * ((3 / s) * Real.exp (-s)) = (3 / s) * Real.exp (2 - s) := by
    rw [show (2 : ℝ) - s = 2 + (-s) by ring, Real.exp_add]; ring
  rw [h1]
  have hexp_le : Real.exp (2 - s) ≤ Real.exp (-11) := Real.exp_le_exp.mpr (by linarith)
  have h3s : 3 / s ≤ 3 / 13 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have he1_lb : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he11_lb : (27182818 / 10000000 : ℝ) ^ (11 : ℕ) ≤ Real.exp 11 := by
    have hpow : Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    exact pow_le_pow_left₀ (by norm_num) he1_lb 11
  have heneg11 : Real.exp (-11) ≤ ((27182818 / 10000000 : ℝ) ^ (11 : ℕ))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) he11_lb
  have hmul : (3 / s) * Real.exp (2 - s) ≤ (3 / 13) * ((27182818 / 10000000 : ℝ) ^ (11 : ℕ))⁻¹ :=
    mul_le_mul h3s (hexp_le.trans heneg11) (Real.exp_pos _).le (by norm_num)
  exact hmul.trans (by norm_num)

/-- Explicit upper bound `Real.exp 2 * h_bjs s ≤ 1 / 10` for `s ≥ 5.30`. -/
theorem exp_two_mul_h_bjs_le_of_ge_530 {s : ℝ} (hs : 530 / 100 ≤ s) :
    Real.exp 2 * h_bjs s ≤ 1 / 10 := by
  have hs3 : 3 ≤ s := by linarith
  rw [h_bjs_of_three_le hs3]
  have h1 : Real.exp 2 * ((3 / s) * Real.exp (-s)) = (3 / s) * Real.exp (2 - s) := by
    rw [show (2 : ℝ) - s = 2 + (-s) by ring, Real.exp_add]; ring
  rw [h1]
  have hexp_le : Real.exp (2 - s) ≤ Real.exp (-(33 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have h3s : 3 / s ≤ 3 / (530 / 100) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have he_lb : (6 : ℝ) ≤ Real.exp (33 / 10 : ℝ) := by
    have ht := taylor7_le_exp (x := (33 / 10 : ℝ)) (by norm_num)
    linarith
  have heneg : Real.exp (-(33 / 10 : ℝ)) ≤ 1 / 6 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) he_lb
  have hmul : (3 / s) * Real.exp (2 - s) ≤ (3 / (530 / 100)) * (1 / 6) :=
    mul_le_mul h3s (hexp_le.trans heneg) (Real.exp_pos _).le (by norm_num)
  exact hmul.trans (by norm_num)

/-- Large-`s` Buchstab enclosures from `buchstabSeriesPremise_proved` and `fHat_le_bjs_universal`:
for all `s ≥ 13`, `1 - 11 / 100000 ≤ buchstabf cBuchstab s` and `buchstabF cBuchstab s ≤ 1 + 11 / 100000`. -/
theorem buchstabF_and_f_enclosure_of_ge_13 {s : ℝ} (hs : 13 ≤ s) :
    buchstabF cBuchstab s ≤ 1 + 11 / 100000 ∧ 1 - 11 / 100000 ≤ buchstabf cBuchstab s := by
  have hs1 : 1 ≤ s := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hodd := BuchstabSwitching.External.buchstabSeriesPremise_proved.hasSum_odd hs1
  have heven := BuchstabSwitching.External.buchstabSeriesPremise_proved.hasSum_even hs2
  have hk2_sq_lt1 : ((9607 / 10000 : ℝ) ^ 2) < 1 := by norm_num
  have hgeom : Summable (fun k : ℕ => ((9607 / 10000 : ℝ) ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) hk2_sq_lt1
  have hgeom_val : (∑' k : ℕ, ((9607 / 10000 : ℝ) ^ 2) ^ k) = (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (by norm_num) hk2_sq_lt1
  have hh := exp_two_mul_h_bjs_le_of_ge_13 hs
  have hh_nn : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg s)
  constructor
  · have hsum_le : buchstabF cBuchstab s - 1 ≤
        (2 * (Real.exp 2 * h_bjs s)) * (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹ := by
      rw [← hodd.tsum_eq, ← hgeom_val, ← tsum_mul_left]
      refine hodd.summable.tsum_le_tsum (fun k => ?_) (hgeom.mul_left _)
      have hfb := fHat_le_bjs_universal (2 * k + 1) s (by lia) hs1
      have hpow : (9607 / 10000 : ℝ) ^ (2 * k + 1 - 1) = ((9607 / 10000 : ℝ) ^ 2) ^ k := by
        rw [Nat.add_sub_cancel, ← pow_mul]
      rw [hpow] at hfb
      linarith
    have hbd : (2 * (Real.exp 2 * h_bjs s)) * (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹ ≤ 11 / 100000 := by
      have h1 : 2 * (Real.exp 2 * h_bjs s) ≤ 2 * (39 / 10000000) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹)
      exact h2.trans (by norm_num)
    linarith
  · have hsum_le : 1 - buchstabf cBuchstab s ≤
        (2 * (Real.exp 2 * h_bjs s)) * (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹ := by
      rw [← heven.tsum_eq, ← hgeom_val, ← tsum_mul_left]
      refine heven.summable.tsum_le_tsum (fun k => ?_) (hgeom.mul_left _)
      have hfb := fHat_le_bjs_universal (2 * (k + 1)) s (by lia) hs1
      have hpow_le : (9607 / 10000 : ℝ) ^ (2 * (k + 1) - 1) ≤ ((9607 / 10000 : ℝ) ^ 2) ^ k := by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by lia, pow_succ, pow_mul]
        have hnn : 0 ≤ ((9607 / 10000 : ℝ) ^ 2) ^ k := by positivity
        nlinarith
      have hmul : 2 * Real.exp 2 * (9607 / 10000 : ℝ) ^ (2 * (k + 1) - 1) * h_bjs s ≤
          2 * (Real.exp 2 * h_bjs s) * ((9607 / 10000 : ℝ) ^ 2) ^ k := by
        have h2 := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 2 * (Real.exp 2 * h_bjs s) by linarith)
        linarith
      exact hfb.trans hmul
    have hbd : (2 * (Real.exp 2 * h_bjs s)) * (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹ ≤ 11 / 100000 := by
      have h1 : 2 * (Real.exp 2 * h_bjs s) ≤ 2 * (39 / 10000000) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ (1 - (9607 / 10000 : ℝ) ^ 2)⁻¹)
      exact h2.trans (by norm_num)
    linarith

/-- Certified upper bound `buchstabF cBuchstab 5 ≤ 101 / 100` from `buchstabF_le_buchstabFUbQ`. -/
theorem buchstabF_cBuchstab_five_le : buchstabF cBuchstab 5 ≤ 101 / 100 := by
  have h1 := buchstabF_le_buchstabFUbQ (s := (5 : ℚ)) (m := 4) (by norm_num) (by norm_num) (by lia)
  have h2 : buchstabFUbQ 5 4 ≤ (101 / 100 : ℚ) := by decide +kernel
  have h3 : (buchstabFUbQ 5 4 : ℝ) ≤ (101 / 100 : ℝ) := by
    have hc := Rat.cast_le (K := ℝ).mpr h2; push_cast at hc; exact hc
  push_cast at h1
  exact h1.trans h3

/-- Certified upper bound `buchstabF cBuchstab s ≤ 218 / 100` for all `s ≥ 164 / 100`. -/
theorem buchstabF_cBuchstab_le_218_of_ge {s : ℝ} (hs : 164 / 100 ≤ s) :
    buchstabF cBuchstab s ≤ 218 / 100 := by
  have hanti := buchstabF_antitoneOn cBuchstab_pos
    (by simp only [Set.mem_Ioi]; norm_num : (164 / 100 : ℝ) ∈ Set.Ioi 0)
    (by simp only [Set.mem_Ioi]; linarith : s ∈ Set.Ioi 0) hs
  have h164 : buchstabF cBuchstab (164 / 100) = cBuchstab / (164 / 100) :=
    buchstabF_on_zero_three cBuchstab (by norm_num) (by norm_num)
  rw [h164] at hanti
  have hc := cBuchstab_bounds.2
  have hdiv : cBuchstab / (164 / 100 : ℝ) ≤ (35626 / 10000 : ℝ) / (164 / 100) :=
    div_le_div_of_nonneg_right hc.le (by norm_num)
  exact (hanti.trans hdiv).trans (by norm_num)

end ClosedFormBJSBounds

/-! ### Section 2: Stage-2 Mertens & Panel Corollaries from `abs_sum_prime_inv_pred1_Ico_sub_le` -/

section Stage2MertensAndPanels

/-- Elementary lower bound `230258 / 100000 ≤ Real.log 10`. -/
theorem log_ten_ge : (230258 / 100000 : ℝ) ≤ Real.log 10 := by
  have hexp : Real.exp (230258 / 100000 : ℝ) ≤ 10 := by
    have hsplit : Real.exp (230258 / 100000 : ℝ) =
        (Real.exp (230258 / 400000 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have ht := exp_le_taylor7 (x := (230258 / 400000 : ℝ)) (by norm_num) (by norm_num)
    have ht_le : Real.exp (230258 / 400000 : ℝ) ≤ (1778279 / 1000000 : ℝ) := by
      norm_num at ht; linarith
    rw [hsplit]
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le ht_le 4
    exact hpow.trans (by norm_num)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-- Elementary telescoping upper bound on `∑_{p ∈ Ico a b} 1 / ((p - 1)(p - 2)) ≤ 1 / (a - 2)`
for `a ≥ 3`. -/
private lemma sum_Ico_inv_pred1_pred2_le {a b : ℕ} (ha : 3 ≤ a) :
    ∑ p ∈ Finset.Ico a b, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤ 1 / ((a : ℝ) - 2) := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    have ha' : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact one_div_nonneg.mpr (by linarith)
  · have htele : ∀ n : ℕ, a ≤ n →
        ∑ p ∈ Finset.Ico a n, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) =
          1 / ((a : ℝ) - 2) - 1 / ((n : ℝ) - 2) := by
      intro n
      induction n with
      | zero => intro h; lia
      | succ n ih =>
        intro h
        rcases eq_or_lt_of_le h with rfl | hlt
        · simp
        · have han : a ≤ n := by lia
          rw [Finset.sum_Ico_succ_top han, ih han]
          have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 3 ≤ n)
          have hstep : (1 : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) =
              1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1) := by
            field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]
            ring
          have hcast : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
          rw [hstep, hcast]
          ring
    rw [htele b hab.le]
    have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by lia : 3 ≤ b)
    have hnn : 0 ≤ 1 / ((b : ℝ) - 2) := one_div_nonneg.mpr (by linarith)
    linarith

/-- **Stage-2 All-Levels Mertens Condition above `10 ^ 28`** (`K = 1 + 71 / 100000000`):
proved directly from the verbatim `MertensAndEulerFromCesaro.abs_sum_prime_inv_pred1_Ico_sub_le`
hypothesis. -/
theorem allLevelsMertensCond_from_ten_pow_28
    (hPrimePred1 : ∀ {w z₁ : ℝ}, (10 : ℝ) ^ (20 : ℕ) ≤ w → w ≤ z₁ →
      |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
          Real.log (Real.log z₁ / Real.log w)| ≤
        451 / (w ^ (1 / 4 : ℝ) * Real.log w))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 10 ^ 28 ≤ p) :
    BuchstabSwitching.AllLevelsMertensCond gTot P (1 + 71 / 100000000) := by
  rw [BuchstabSwitching.allLevelsMertensCond_iff_from_one]
  refine BuchstabSwitching.allLevelsMertensCondFrom_of_prod_bound
    (u₀ := (10 : ℝ) ^ (28 : ℕ)) (by norm_num) (by norm_num)
    (fun p hp => ?_) (fun p hp => by exact_mod_cast (hP p hp).2) (fun w z₁ hw hwz => ?_)
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := le_trans (by norm_num : 3 ≤ 10 ^ 28) (hP p hp).2
      exact_mod_cast this
    unfold gTot
    exact ⟨one_div_nonneg.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hw28 : (10 : ℝ) ^ (28 : ℕ) ≤ w := (le_max_left _ _).trans hw
    have hw20 : (10 : ℝ) ^ (20 : ℕ) ≤ w := le_trans (by norm_num) hw28
    have hw3 : (3 : ℝ) ≤ w := le_trans (by norm_num) hw28
    have hsub : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆
        (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hpw, hpz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpz⟩,
        (hP p hpP).1⟩
    have hterm : ∀ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
        (1 - gTot p)⁻¹ ≤ Real.exp (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := hw3.trans (Finset.mem_filter.mp hp).2.1
      have heq : (1 - gTot p)⁻¹ = 1 + (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) := by
        unfold gTot
        have d1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have d2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hsub1 : (1 : ℝ) - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [d1]; ring
        rw [hsub1, inv_div]
        field_simp [d1, d2]; ring
      rw [heq, add_comm]
      exact Real.add_one_le_exp _
    have hprod_le :
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - gTot p)⁻¹ ≤
          Real.exp (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
              (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)))) := by
      calc ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - gTot p)⁻¹
          ≤ ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
              Real.exp (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) hterm
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := hw3.trans (Finset.mem_filter.mp hp).2.1
            unfold gTot
            have : 1 / ((p : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            exact inv_nonneg.mpr (by linarith)
        _ = Real.exp (∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
              (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)))) := by
            rw [Real.exp_sum]
        _ ≤ Real.exp (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
              (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)))) := by
            refine Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_)
            have hp3 : (3 : ℝ) ≤ (p : ℝ) :=
              hw3.trans ((Nat.le_ceil w).trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1))
            have h1 : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
            have h2 : 0 ≤ 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) :=
              one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
            linarith
    have hS1 := (abs_le.mp (hPrimePred1 hw20 hwz.le)).2
    have hS2 : ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
        (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤ 1 / 10 ^ 27 := by
      have ha3 : 3 ≤ Nat.ceil w := by
        have hle : (3 : ℝ) ≤ (Nat.ceil w : ℝ) := hw3.trans (Nat.le_ceil w)
        exact_mod_cast hle
      have hsub2 : (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime ⊆
          Finset.Ico (Nat.ceil w) (Nat.ceil z₁) := Finset.filter_subset _ _
      have hle1 : ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤
          ∑ p ∈ Finset.Ico (Nat.ceil w) (Nat.ceil z₁),
            (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun p hp _ => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans ha3 (Finset.mem_Ico.mp hp).1
        exact one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
      have hle2 := sum_Ico_inv_pred1_pred2_le (b := Nat.ceil z₁) ha3
      have hle3 : 1 / ((Nat.ceil w : ℝ) - 2) ≤ 1 / 10 ^ 27 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have hcl := Nat.le_ceil w
        linarith
      exact (hle1.trans hle2).trans hle3
    have hw_qtr : (10 : ℝ) ^ (7 : ℕ) ≤ w ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num) hw28 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((10 : ℝ) ^ (28 : ℕ)) ^ (1 / 4 : ℝ) = (10 : ℝ) ^ (7 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hw_log : (64 : ℝ) ≤ Real.log w := by
      have h1 : Real.log ((10 : ℝ) ^ (28 : ℕ)) ≤ Real.log w :=
        Real.log_le_log (by norm_num) hw28
      rw [Real.log_pow] at h1
      have h10 := log_ten_ge
      push_cast at h1
      linarith
    have herr_bd : 451 / (w ^ (1 / 4 : ℝ) * Real.log w) ≤ 705 / 1000000000 := by
      have hden : (10 : ℝ) ^ (7 : ℕ) * 64 ≤ w ^ (1 / 4 : ℝ) * Real.log w :=
        mul_le_mul hw_qtr hw_log (by norm_num) (by positivity)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans (by norm_num)
    have hsum_bd :
        ∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime,
            (1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2))) ≤
          Real.log (Real.log z₁ / Real.log w) + 706 / 1000000000 := by
      rw [Finset.sum_add_distrib]
      linarith
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlz : 0 < Real.log z₁ := Real.log_pos (by linarith)
    have hexp_c : Real.exp (706 / 1000000000 : ℝ) ≤ 1 + 71 / 100000000 := by
      have ht := exp_le_taylor7 (x := (706 / 1000000000 : ℝ)) (by norm_num) (by norm_num)
      norm_num at ht; linarith
    calc ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - gTot p)⁻¹
        ≤ Real.exp (Real.log (Real.log z₁ / Real.log w) + 706 / 1000000000) :=
          hprod_le.trans (Real.exp_le_exp.mpr hsum_bd)
      _ = Real.exp (706 / 1000000000) * (Real.log z₁ / Real.log w) := by
          rw [Real.exp_add, Real.exp_log (div_pos hlz hlw), mul_comm]
      _ ≤ (1 + 71 / 100000000) * (Real.log z₁ / Real.log w) :=
          mul_le_mul_of_nonneg_right hexp_c (div_nonneg hlz.le hlw.le)

/-- Converts `abs_sum_prime_inv_pred1_Ico_sub_le` into `PrimeRecipPredPanelBound N x δ_rec`
for any monotone grid `x` with `10 ^ 20 ≤ x 0` and `451 / ((x 0)^(1/4) * log (x 0)) ≤ δ_rec`. -/
theorem primeRecipPredPanelBound_of_pred1 {N K : ℕ} {x : Fin (K + 1) → ℝ} {δ_rec : ℝ}
    (hPrimePred1 : ∀ {w z₁ : ℝ}, (10 : ℝ) ^ (20 : ℕ) ≤ w → w ≤ z₁ →
      |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
          Real.log (Real.log z₁ / Real.log w)| ≤
        451 / (w ^ (1 / 4 : ℝ) * Real.log w))
    (hx_mono : Monotone x) (hx0 : (10 : ℝ) ^ (20 : ℕ) ≤ x 0)
    (hδ : 451 / ((x 0) ^ (1 / 4 : ℝ) * Real.log (x 0)) ≤ δ_rec) :
    PrimeRecipPredPanelBound N x δ_rec := by
  intro k
  have h0k : x 0 ≤ x k.castSucc := hx_mono (Fin.zero_le k.castSucc)
  have hkk : x k.castSucc ≤ x k.succ := hx_mono (Fin.castSucc_le_succ k)
  have hwk20 : (10 : ℝ) ^ (20 : ℕ) ≤ x k.castSucc := hx0.trans h0k
  have hsub : (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter
      (fun q => q.Prime ∧ ¬ q ∣ N) ⊆
      (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨h1, h2, _⟩
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hsum_le :
      ∑ q ∈ (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter
          (fun q => q.Prime ∧ ¬ q ∣ N), (1 : ℝ) / ((q : ℝ) - 1) ≤
        ∑ q ∈ (Finset.Ico (Nat.ceil (x k.castSucc)) (Nat.ceil (x k.succ))).filter Nat.Prime,
          (1 : ℝ) / ((q : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    exact one_div_nonneg.mpr (by linarith)
  have hpred := (abs_le.mp (hPrimePred1 hwk20 hkk)).2
  have hx0_pos : 0 < x 0 := lt_of_lt_of_le (by norm_num) hx0
  have hlog_pos : 0 < Real.log (x 0) := Real.log_pos (lt_of_lt_of_le (by norm_num) hx0)
  have hden_le : (x 0) ^ (1 / 4 : ℝ) * Real.log (x 0) ≤
      (x k.castSucc) ^ (1 / 4 : ℝ) * Real.log (x k.castSucc) :=
    mul_le_mul (Real.rpow_le_rpow hx0_pos.le h0k (by norm_num))
      (Real.log_le_log hx0_pos h0k) hlog_pos.le (Real.rpow_nonneg (hx0_pos.le.trans h0k) _)
  have herr_le : 451 / ((x k.castSucc) ^ (1 / 4 : ℝ) * Real.log (x k.castSucc)) ≤ δ_rec :=
    (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (Real.rpow_pos_of_pos hx0_pos _) hlog_pos) hden_le).trans hδ
  linarith

end Stage2MertensAndPanels

/-! ### Section 3: General Two-Stage Bilinear BJS Sieve (`twoStageLowerSieveSpec`, `twoStageUpperSubSieveFamily`) -/

section TwoStageBilinearSieve

/-- Squarefree low-prime (`< z₀`) factor of `d`. -/
def splitLo (z₀ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (· < z₀), p

/-- Squarefree high-prime (`≥ z₀`) factor of `d`. -/
def splitHi (z₀ d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter (z₀ ≤ ·), p

private lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d :=
  Nat.prod_primeFactors_of_squarefree hd

private lemma prime_dvd_prod_mem {S : Finset ℕ} {q : ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime) (hd : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  induction S using Finset.cons_induction with
  | empty => exact absurd hd hq.not_dvd_one
  | cons a s ha ih =>
    rw [Finset.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqs
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (hS a (Finset.mem_cons_self a s))).mp hqa
      subst heq; exact Finset.mem_cons_self q s
    · exact Finset.mem_cons_of_mem (ih (fun p hp => hS p (Finset.mem_cons_of_mem hp)) hqs)

private lemma coprime_of_pos_primeFactors_lt_ge {z₀ d₁ d₂ : ℕ}
    (h1pos : 0 < d₁) (h2pos : 0 < d₂)
    (h1 : ∀ p ∈ d₁.primeFactors, p < z₀) (h2 : ∀ p ∈ d₂.primeFactors, z₀ ≤ p) :
    Nat.Coprime d₁ d₂ := by
  by_contra hnc
  obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hnc
  have hp1 : p ∈ d₁.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd.trans (Nat.gcd_dvd_left d₁ d₂), by lia⟩
  have hp2 : p ∈ d₂.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd.trans (Nat.gcd_dvd_right d₁ d₂), by lia⟩
  have hlt := h1 p hp1
  have hge := h2 p hp2
  lia

private lemma splitLo_mul_eq {z₀ d₁ d₂ : ℕ}
    (h1sq : Squarefree d₁) (h2sq : Squarefree d₂) (h1pos : 0 < d₁) (h2pos : 0 < d₂)
    (h1 : ∀ p ∈ d₁.primeFactors, p < z₀) (h2 : ∀ p ∈ d₂.primeFactors, z₀ ≤ p) :
    splitLo z₀ (d₁ * d₂) = d₁ ∧ splitHi z₀ (d₁ * d₂) = d₂ := by
  have hpf : (d₁ * d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors :=
    Nat.primeFactors_mul (by lia) (by lia)
  have hlo : (d₁ * d₂).primeFactors.filter (· < z₀) = d₁.primeFactors := by
    rw [hpf]; ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hlt⟩
      · exact hp
      · have := h2 p hp; lia
    · intro hp; exact ⟨Or.inl hp, h1 p hp⟩
  have hhi : (d₁ * d₂).primeFactors.filter (z₀ ≤ ·) = d₂.primeFactors := by
    rw [hpf]; ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp | hp, hge⟩
      · have := h1 p hp; lia
      · exact hp
    · intro hp; exact ⟨Or.inr hp, h2 p hp⟩
  exact ⟨by unfold splitLo; rw [hlo]; exact prod_primeFactors_eq_of_squarefree h1sq,
         by unfold splitHi; rw [hhi]; exact prod_primeFactors_eq_of_squarefree h2sq⟩

private lemma mul_injOn_split {z₀ : ℕ} {A B : Finset ℕ}
    (hA : ∀ d ∈ A, Squarefree d ∧ 0 < d ∧ ∀ p ∈ d.primeFactors, p < z₀)
    (hB : ∀ d ∈ B, Squarefree d ∧ 0 < d ∧ ∀ p ∈ d.primeFactors, z₀ ≤ p) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((A ×ˢ B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
  rcases Finset.mem_product.mp h1 with ⟨ha1, hb1⟩
  rcases Finset.mem_product.mp h2 with ⟨ha2, hb2⟩
  obtain ⟨ha1s, ha1p, ha1f⟩ := hA a₁ ha1
  obtain ⟨hb1s, hb1p, hb1f⟩ := hB b₁ hb1
  obtain ⟨ha2s, ha2p, ha2f⟩ := hA a₂ ha2
  obtain ⟨hb2s, hb2p, hb2f⟩ := hB b₂ hb2
  have hs1 := splitLo_mul_eq ha1s hb1s ha1p hb1p ha1f hb1f
  have hs2 := splitLo_mul_eq ha2s hb2s ha2p hb2p ha2f hb2f
  dsimp only at heq
  have heq1 : a₁ = a₂ := by rw [← hs1.1, heq, hs2.1]
  have heq2 : b₁ = b₂ := by rw [← hs1.2, heq, hs2.2]
  exact Prod.ext heq1 heq2

private lemma sqfreeMobiusLam_mul_of_coprime {d₁ d₂ : ℕ}
    (h1pos : 0 < d₁) (h2pos : 0 < d₂) (hcop : Nat.Coprime d₁ d₂) :
    sqfreeMobiusLam (d₁ * d₂) = sqfreeMobiusLam d₁ * sqfreeMobiusLam d₂ := by
  unfold sqfreeMobiusLam
  rw [Nat.primeFactors_mul (by lia) (by lia)]
  have hdisj : Disjoint d₁.primeFactors d₂.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpr := (Nat.mem_primeFactors.mp hp1).1
    have hdvd : p ∣ Nat.gcd d₁ d₂ :=
      Nat.dvd_gcd (Nat.mem_primeFactors.mp hp1).2.1 (Nat.mem_primeFactors.mp hp2).2.1
    rw [hcop.gcd_eq_one] at hdvd
    exact hpr.not_dvd_one hdvd
  rw [Finset.card_union_of_disjoint hdisj, pow_add]

/-- Bilinear Möbius weight for the Two-Stage Lower Sieve:
`μ(d) * (1_{U₁×L₂} + 1_{L₁×U₂} - 1_{U₁×U₂})`, always satisfying `|lam d| ≤ 1`. -/
def bilinearLowerLam (z₀ : ℕ) (D₁m D₁p D₂m D₂p : Finset ℕ) (d : ℕ) : ℝ :=
  let d₁ := splitLo z₀ d
  let d₂ := splitHi z₀ d
  sqfreeMobiusLam d *
    ((if d₁ ∈ D₁p ∧ d₂ ∈ D₂m then (1 : ℝ) else 0) +
     (if d₁ ∈ D₁m ∧ d₂ ∈ D₂p then (1 : ℝ) else 0) -
     (if d₁ ∈ D₁p ∧ d₂ ∈ D₂p then (1 : ℝ) else 0))

theorem abs_bilinearLowerLam_le_one (z₀ : ℕ) (D₁m D₁p D₂m D₂p : Finset ℕ) (d : ℕ) :
    |bilinearLowerLam z₀ D₁m D₁p D₂m D₂p d| ≤ 1 := by
  unfold bilinearLowerLam
  rw [abs_mul, abs_sqfreeMobiusLam, one_mul]
  by_cases h1p : splitLo z₀ d ∈ D₁p <;>
    by_cases h1m : splitLo z₀ d ∈ D₁m <;>
    by_cases h2p : splitHi z₀ d ∈ D₂p <;>
    by_cases h2m : splitHi z₀ d ∈ D₂m <;>
    simp [h1p, h1m, h2p, h2m]

private lemma sievePrimes_split_z0 {N z₀ z : ℕ} (hz₀ : z₀ ≤ z) :
    sievePrimes N z₀ ∪ largeBlockPrimes N z z₀ = sievePrimes N z := by
  have h1 : smallBlockPrimes N z z₀ = sievePrimes N z₀ := by
    ext p
    simp only [smallBlockPrimes, sievePrimes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpr, hnd⟩, hlt⟩; exact ⟨hlt, hpr, hnd⟩
    · rintro ⟨hlt, hpr, hnd⟩; exact ⟨⟨lt_of_lt_of_le hlt hz₀, hpr, hnd⟩, hlt⟩
  rw [← h1]
  exact smallBlock_union_largeBlock N z z₀

private lemma disjoint_sievePrimes_largeBlock {N z₀ z : ℕ} :
    Disjoint (sievePrimes N z₀) (largeBlockPrimes N z z₀) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hlt := (mem_sievePrimes_iff.mp h1).1
  have hge := (Finset.mem_filter.mp h2).2
  lia

theorem VN_eq_VN_mul_sieveV_large {N z₀ z : ℕ} (hz₀ : z₀ ≤ z) :
    BuchstabSwitching.External.VN N z =
      BuchstabSwitching.External.VN N z₀ * sieveV gTot (largeBlockPrimes N z z₀) := by
  rw [← sieveV_gTot_sievePrimes_eq_VN, ← sieveV_gTot_sievePrimes_eq_VN,
    ← sievePrimes_split_z0 hz₀]
  exact Finset.prod_union disjoint_sievePrimes_largeBlock

/-- Single-level Bonferroni pre-sieved upper divisor set on `sievePrimes N z₀`. -/
def bonfPreSievedUpperSingleDset (N z₀ q1_cut p_star m : ℕ) (D₀ : ℝ) : Finset ℕ :=
  hybridBonfDset (exactBlockPrimes N z₀ q1_cut) (bonfBlockPrimes N z₀ q1_cut p_star)
    (largeBlockPrimes N z₀ p_star) (fun S₂ => S₂.card ≤ 2 * m) (DPlus D₀)

/-- Single-level pointwise upper dominance of `bonfPreSievedUpperSingleDset`. -/
theorem bonfPreSievedUpperSingle_dom {N z₀ q1_cut p_star m : ℕ} (hq1 : q1_cut ≤ p_star)
    {D₀ : ℝ} (hD₀ : 1 ≤ D₀) (a : ℕ) :
    (if ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0) ≤
      ∑ d ∈ bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀,
        if d ∣ a then sqfreeMobiusLam d else 0 := by
  -- Reuse `bonfPreSievedUpperSubSieveFamily` at a dummy `y = z₀ + 1`? Even cleaner: direct 10-line proof
  -- via `hybridBonf_divisibility_sum_eq` + `bonf_bilinear_upper_real`!
  set Q₁ := exactBlockPrimes N z₀ q1_cut
  set P₂ := bonfBlockPrimes N z₀ q1_cut p_star
  set P' := largeBlockPrimes N z₀ p_star
  have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z₀ q1_cut p_star
  have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
  have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z₀ q1_cut p_star
  have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  unfold bonfPreSievedUpperSingleDset
  rw [hybridBonf_divisibility_sum_eq h12 h13 h23 hprime _ (DPlus D₀) a]
  set I₀ : ℝ := if (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) then (1 : ℝ) else 0
  set I₁ : ℝ := if P'.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0
  have hP'_pos : ∀ p ∈ P'.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
    (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
  have hα_hi : I₀ ≤ ∑ S₁ ∈ Q₁.powerset, ∑ S₂ ∈ P₂.powerset.filter (fun S => S.card ≤ 2 * m),
      if (∀ p ∈ S₁, p ∣ a) ∧ (∀ p ∈ S₂, p ∣ a) then (-1 : ℝ) ^ (S₁.card + S₂.card) else 0 := by
    have h1 := (bonferroni_hybrid_pointwise Q₁ P₂ a m h12).2
    have hcast := Int.cast_le (R := ℝ).mpr h1
    push_cast at hcast
    simpa [I₀, apply_ite (Int.cast : ℤ → ℝ)] using hcast
  have hβ_hi := rosser_iwaniec_pointwise_upper (P'.filter (fun p => p ∣ a)) D₀ hP'_pos hD₀
  have hI₀_nn : 0 ≤ I₀ := by dsimp [I₀]; split_ifs <;> norm_num
  have hI₁_nn : 0 ≤ I₁ := by dsimp [I₁]; split_ifs <;> norm_num
  have hbilin := BuchstabSwitchingK2.bonf_bilinear_upper_real hI₀_nn hI₁_nn hα_hi hβ_hi
  have hiff : (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
      ((∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a)) ∧ P'.filter (fun p => p ∣ a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    constructor
    · intro h
      refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
      · have hm := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)
        exact h p (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2
      · have hm := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)
        exact h p (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2
      · have hm := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)
        exact h p (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2
    · rintro ⟨⟨hQ, hP2⟩, hP'⟩ r hr hpr hnd
      have hmem : r ∈ sievePrimes N z₀ := mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hnd⟩
      rw [← threeBlock_union_eq_sievePrimes hq1] at hmem
      rcases Finset.mem_union.mp hmem with h12m | h3m
      · rcases Finset.mem_union.mp h12m with h1m | h2m
        · exact hQ r h1m
        · exact hP2 r h2m
      · exact hP' h3m
  have hprod : I₀ * I₁ =
      if ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0 := by
    dsimp [I₀, I₁]
    by_cases hA : (∀ p ∈ Q₁, ¬ p ∣ a) ∧ (∀ p ∈ P₂, ¬ p ∣ a) <;>
      by_cases hB : P'.filter (fun p => p ∣ a) = ∅
    · have hC : ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a := hiff.mpr ⟨hA, hB⟩
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
    · have hC : ¬ (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hB (hiff.mp h).2
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
    · have hC : ¬ (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
      rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, zero_mul]
    · have hC : ¬ (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
      rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, zero_mul]
  linarith

/-- Properties of divisors in `bonfPreSievedUpperSingleDset`: squarefree, positive, coprime,
`z₀`-smooth, and bounded by `bonfDivisorCap q1_cut p_star (2 * m) * D₀`. -/
theorem bonfPreSievedUpperSingle_props {N z₀ q1_cut p_star m : ℕ}
    (hEven : Even N) (hq1 : q1_cut ≤ p_star) (hp_star : 2 ≤ p_star)
    {D₀ : ℝ} (hD₀ : 1 < D₀) :
    ∀ d ∈ bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀,
      Squarefree d ∧ (0 < d ∧ Nat.Coprime d N) ∧
        (∀ r : ℕ, r.Prime → r ∣ d → r < z₀) ∧
        (d : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D₀ := by
  intro d hd
  have hprime : ∀ p ∈ (exactBlockPrimes N z₀ q1_cut ∪ bonfBlockPrimes N z₀ q1_cut p_star) ∪
      largeBlockPrimes N z₀ p_star, p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  have hsqf := hybridBonfDset_squarefree hprime _ (DPlus D₀) d hd
  rcases Finset.mem_image.mp hd with ⟨⟨⟨S₁, S₂⟩, T⟩, hmem, rfl⟩
  have hm := Finset.mem_product.mp hmem
  have hm1 := Finset.mem_product.mp hm.1
  have hS₁ : S₁ ⊆ exactBlockPrimes N z₀ q1_cut := Finset.mem_powerset.mp hm1.1
  have hS₂_f := Finset.mem_filter.mp hm1.2
  have hS₂ : S₂ ⊆ bonfBlockPrimes N z₀ q1_cut p_star := Finset.mem_powerset.mp hS₂_f.1
  have hT_f := Finset.mem_filter.mp hm.2
  have hT : T ⊆ largeBlockPrimes N z₀ p_star := Finset.mem_powerset.mp hT_f.1
  have hsub : (S₁ ∪ S₂) ∪ T ⊆ sievePrimes N z₀ := by
    rw [← threeBlock_union_eq_sievePrimes hq1]
    exact Finset.union_subset_union (Finset.union_subset_union hS₁ hS₂) hT
  have hpr : ∀ p ∈ (S₁ ∪ S₂) ∪ T, p.Prime := fun p hp => sievePrimes_prime p (hsub hp)
  have hpos : 0 < ∏ p ∈ (S₁ ∪ S₂) ∪ T, p := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hcop : Nat.Coprime (∏ p ∈ (S₁ ∪ S₂) ∪ T, p) N := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hsp := mem_sievePrimes_iff.mp (hsub hp)
    exact hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2
  have hsmooth : ∀ r : ℕ, r.Prime → r ∣ ∏ p ∈ (S₁ ∪ S₂) ∪ T, p → r < z₀ := by
    intro r hr hrd
    have hmem' : r ∈ (∏ p ∈ (S₁ ∪ S₂) ∪ T, p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hrd, by lia⟩
    have hpf : (∏ p ∈ (S₁ ∪ S₂) ∪ T, p).primeFactors = (S₁ ∪ S₂) ∪ T := by
      have hsq : Squarefree (∏ p ∈ (S₁ ∪ S₂) ∪ T, p) := hsqf
      ext q; simp only [Nat.mem_primeFactors, ne_eq, hpos.ne', not_false_eq_true, and_true]
      constructor
      · rintro ⟨hq, hqd⟩
        exact prime_dvd_prod_mem hq hpr hqd
      · intro hq; exact ⟨hpr q hq, Finset.dvd_prod_of_mem _ hq⟩
    rw [hpf] at hmem'
    exact (mem_sievePrimes_iff.mp (hsub hmem')).1
  have hdisj12 : Disjoint S₁ S₂ :=
    Finset.disjoint_of_subset_left hS₁
      (Finset.disjoint_of_subset_right hS₂ (disjoint_exactBlock_bonfBlock N z₀ q1_cut p_star))
  have hdisj123 : Disjoint (S₁ ∪ S₂) T := by
    refine Finset.disjoint_of_subset_left (Finset.union_subset_union hS₁ hS₂)
      (Finset.disjoint_of_subset_right hT ?_)
    rw [exactBlock_union_bonfBlock_eq_smallBlock hq1]
    exact disjoint_smallBlock_largeBlock N z₀ p_star
  have h1 : ∏ p ∈ S₁, p ≤ oddPrimorial q1_cut := by
    have hle1 : ∏ p ∈ S₁, p ≤ ∏ p ∈ exactBlockPrimes N z₀ q1_cut, p :=
      Finset.prod_le_prod_of_subset_of_one_le hS₁ fun p hp _ => (exactBlockPrimes_prime p hp).pos
    exact hle1.trans (prod_smallBlockPrimes_le_oddPrimorial hEven)
  have h2 : ∏ p ∈ S₂, p ≤ (p_star - 1) ^ (2 * m) := by
    have hle : ∏ p ∈ S₂, p ≤ (p_star - 1) ^ S₂.card := by
      calc ∏ p ∈ S₂, p ≤ ∏ _p ∈ S₂, (p_star - 1) := by
            refine Finset.prod_le_prod fun p hp => ?_
            have hlt := (Finset.mem_filter.mp (hS₂ hp)).2.2
            lia
        _ = (p_star - 1) ^ S₂.card := by rw [Finset.prod_const]
    exact hle.trans (Nat.pow_le_pow_right (by lia) hS₂_f.2)
  have hcap : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) := by
    have hnat : ∏ p ∈ S₁ ∪ S₂, p ≤ bonfDivisorCap q1_cut p_star (2 * m) := by
      rw [Finset.prod_union hdisj12]
      exact Nat.mul_le_mul h1 h2
    exact_mod_cast hnat
  have hT_lt : (∏ p ∈ T, (p : ℝ)) < D₀ := DPlus_prod_lt D₀ T hD₀ hT_f.2
  have hT_cast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D₀ := by simpa [Nat.cast_prod] using hT_lt.le
  have hd_le : ((∏ p ∈ (S₁ ∪ S₂) ∪ T, p : ℕ) : ℝ) ≤
      (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D₀ := by
    rw [Finset.prod_union hdisj123, Nat.cast_mul]
    exact mul_le_mul hcap hT_cast (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hsqf, ⟨hpos, hcop⟩, hsmooth, hd_le⟩

/-- Stage-2 even-depth `T_sum` BJS bound on `P' = largeBlockPrimes N z p_star`. -/
private lemma bjs_T_sum_even_ub_tp {N z p_star : ℕ} {D_RI ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ^ 2 ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let P' := largeBlockPrimes N z p_star
    let s := Real.log D_RI / Real.log (z : ℝ)
    sieveV gTot P' * (buchstabf cBuchstab s - ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) ≤
      sieveV gTot P' - ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' := by
  intro P' s
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hs_ge2 : 2 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs_ge1 : 1 ≤ s := by linarith
  have hT_shift :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k) D_RI P' =
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * (k + 1)) D_RI P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_ub :
      ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * (k + 1)) D_RI P' ≤
        sieveV gTot P' *
          ((1 - buchstabf cBuchstab s) + ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s) := by
    have h1 :
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * (k + 1)) D_RI P' ≤
          sieveV gTot P' *
            (∑ k ∈ Finset.range P'.card, fHat (2 * (k + 1)) s +
              ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk1 : 1 ≤ 2 * (k + 1) := by lia
      have hDz' : if (2 * (k + 1)) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
        simp [hDz]
      exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
    have hf_le : ∑ k ∈ Finset.range P'.card, fHat (2 * (k + 1)) s ≤ 1 - buchstabf cBuchstab s := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum
        hs_ge2 P'.card
      have hshift :
          ∑ k ∈ Finset.Icc 1 P'.card, fHat (2 * k) s =
            ∑ k ∈ Finset.range P'.card, fHat (2 * (k + 1)) s := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
      linarith
    have hE_le : ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s ≤
        ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
      calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * (k + 1)) s
          ≤ ∑ k ∈ Finset.range P'.card,
              (ε * tauBJS c_seq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s) :=
            Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * (k + 1)) s (by lia) hs_ge1
        _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1))) *
              Real.exp 2 * h_bjs s := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ ε * C2_bjs c_seq ε * Real.exp 2 * h_bjs s := by
            have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1)) ≤
                C2_bjs c_seq ε :=
              (tauBJS_even_summable hε0 hε hc).sum_le_tsum (Finset.range P'.card) fun k _ =>
                tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) (2 * (k + 1))
            have hh_nn : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg s)
            have hstep : ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * (k + 1))) ≤
                ε * C2_bjs c_seq ε := mul_le_mul_of_nonneg_left hτ_le hε0.le
            have hstep2 := mul_le_mul_of_nonneg_right hstep hh_nn
            linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hf_le hE_le) hVP'_nn)
  rw [hT_shift]; linarith

/-- Stage-2 odd-depth `T_sum` BJS bound on `P' = largeBlockPrimes N z p_star`. -/
private lemma bjs_T_sum_odd_ub_tp {N z p_star : ℕ} {D_RI ε : ℝ} {c_seq : ℕ → ℝ}
    (hEven : Even N) (hz2 : 2 ≤ z) (hDz : (z : ℝ) ≤ D_RI)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) (hc : ValidDecaySeq c_seq)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z p_star) (1 + ε)) :
    let P' := largeBlockPrimes N z p_star
    let s := Real.log D_RI / Real.log (z : ℝ)
    sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' ≤
      sieveV gTot P' * (buchstabF cBuchstab s + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) := by
  intro P' s
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hK1 : 1 ≤ 1 + ε := by linarith
  have hP' : ∀ p ∈ P', 2 ≤ p ∧ (p : ℝ) < (z : ℝ) := fun p hp =>
    ⟨(largeBlockPrimes_prime p hp).two_le,
      by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)).1⟩
  have hg : ∀ p ∈ P', 0 ≤ gTot p ∧ gTot p ≤ 1 := fun p hp =>
    gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hVP'_nn : 0 ≤ sieveV gTot P' := sieveV_nonneg fun p hp => (hg p hp).2
  have hs_ge1 : 1 ≤ s := by
    rw [show s = Real.log D_RI / Real.log (z : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1), one_mul]
    exact Real.log_le_log (by positivity) hDz
  have hT_shift :
      ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D_RI P' =
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) D_RI P' := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; lia
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; lia
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; lia
  have hT_ub :
      ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) D_RI P' ≤
        sieveV gTot P' *
          ((buchstabF cBuchstab s - 1) + ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s) := by
    have h1 :
        ∑ k ∈ Finset.range P'.card, T_sum gTot (2 * k + 1) D_RI P' ≤
          sieveV gTot P' *
            (∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s +
              ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk1 : 1 ≤ 2 * k + 1 := by lia
      have hDz' : if (2 * k + 1) % 2 = 0 then (z : ℝ) ^ 2 ≤ D_RI else (z : ℝ) ≤ D_RI := by
        simp [hDz]
      exact T_sum_le_fHat_add_E_bjs hk1 hz1 hDz' hP' hg hK1 hMertens
    have hf_le : ∑ k ∈ Finset.range P'.card, fHat (2 * k + 1) s ≤ buchstabF cBuchstab s - 1 := by
      have hbr := BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
        hs_ge1 P'.card
      linarith
    have hE_le : ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s ≤
        ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
      calc ∑ k ∈ Finset.range P'.card, E_bjs (1 + ε) (2 * k + 1) s
          ≤ ∑ k ∈ Finset.range P'.card,
              (ε * tauBJS c_seq ε (2 * k + 1) * Real.exp 2 * h_bjs s) :=
            Finset.sum_le_sum fun k _ => E_bjs_le_tauBJS hε0 hε hc (2 * k + 1) s (by lia) hs_ge1
        _ = ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1)) *
              Real.exp 2 * h_bjs s := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ ε * C1_bjs c_seq ε * Real.exp 2 * h_bjs s := by
            have hτ_le : ∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1) ≤
                C1_bjs c_seq ε :=
              (tauBJS_odd_summable hε0 hε hc).sum_le_tsum (Finset.range P'.card) fun k _ =>
                tauBJS_nonneg hε0.le (fun j hj => (hc.1 j hj).1.le) (2 * k + 1)
            have hh_nn : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg s)
            have hstep : ε * (∑ k ∈ Finset.range P'.card, tauBJS c_seq ε (2 * k + 1)) ≤
                ε * C1_bjs c_seq ε := mul_le_mul_of_nonneg_left hτ_le hε0.le
            have hstep2 := mul_le_mul_of_nonneg_right hstep hh_nn
            linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hf_le hE_le) hVP'_nn)
  rw [hT_shift]; linarith

/-- Exact Stage-1 upper-sieve totient sum identity and BJS lower/upper bounds on `sievePrimes N z₀`. -/
theorem bonfPreSievedUpperSingle_totient_bounds {N z₀ q1_cut p_star m : ℕ} {D₀ ε₁ : ℝ}
    (hEven : Even N) (hz₀ : 2 ≤ z₀) (hq1 : q1_cut ≤ p_star) (hDz : (z₀ : ℝ) ≤ D₀)
    (hε0 : 0 < ε₁) (hε : ε₁ ≤ 1 / 74)
    (hMertens : AllLevelsMertensCond gTot (largeBlockPrimes N z₀ p_star) (1 + ε₁)) :
    let U₁ := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
    let s₀ := Real.log D₀ / Real.log (z₀ : ℝ)
    BuchstabSwitching.External.VN N z₀ ≤
        (∑ d ∈ U₁, sqfreeMobiusLam d / (Nat.totient d : ℝ)) ∧
      (∑ d ∈ U₁, sqfreeMobiusLam d / (Nat.totient d : ℝ)) ≤
        BuchstabSwitching.External.VN N z₀ *
          ((1 + bonfTailErr q1_cut p_star m) *
            (buchstabF cBuchstab s₀ + ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀)) := by
  intro U₁ s₀
  set Q₁ := exactBlockPrimes N z₀ q1_cut
  set P₂ := bonfBlockPrimes N z₀ q1_cut p_star
  set P' := largeBlockPrimes N z₀ p_star
  have h12 : Disjoint Q₁ P₂ := disjoint_exactBlock_bonfBlock N z₀ q1_cut p_star
  have h13 : Disjoint Q₁ P' := disjoint_exactBlock_largeBlock hq1
  have h23 : Disjoint P₂ P' := disjoint_bonfBlock_largeBlock N z₀ q1_cut p_star
  have hprime : ∀ p ∈ (Q₁ ∪ P₂) ∪ P', p.Prime := by
    rw [threeBlock_union_eq_sievePrimes hq1]
    exact sievePrimes_prime
  have hD₀1 : 1 ≤ D₀ := le_trans (by exact_mod_cast (by lia : 1 ≤ z₀)) hDz
  have hP'_pos : ∀ p ∈ P', 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  have heq : (∑ d ∈ U₁, sqfreeMobiusLam d / (Nat.totient d : ℝ)) =
      sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
        (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P') := by
    dsimp [U₁, bonfPreSievedUpperSingleDset]
    rw [hybridBonf_totient_sum_eq h12 h13 h23 hprime _ (DPlus D₀),
      ri_main_term_upper_eq gTot D₀ P' hP'_pos]
    have hgTrunc_eq : (∑ S₂ ∈ P₂.powerset.filter (fun S => S.card ≤ 2 * m),
        (-1 : ℝ) ^ S₂.card * ∏ p ∈ S₂, gTot p) = gTrunc gTot P₂ (2 * m) := by
      unfold gTrunc elemSym
      have hcard : ∀ S ∈ P₂.powerset.filter (fun S => S.card ≤ 2 * m),
          S.card ∈ Finset.range (2 * m + 1) := fun S hS =>
        Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; lia)
      rw [← Finset.sum_fiberwise_of_maps_to hcard]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfilt : (P₂.powerset.filter (fun S => S.card ≤ 2 * m)).filter (fun S => S.card = j) =
          P₂.powersetCard j := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hsub, _⟩, hc⟩ => ⟨hsub, hc⟩, fun ⟨hsub, hc⟩ => ⟨⟨hsub, hc ▸ hj_le⟩, hc⟩⟩
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hgTrunc_eq]
  rw [heq, VN_eq_threeBlock_prod hq1]
  have hQ₁_nn : 0 ≤ sieveV gTot Q₁ := sieveV_gTot_smallBlock_nonneg hEven
  have hwP₂ : ∀ p ∈ P₂, 0 ≤ gTot p ∧ gTot p < 1 := fun p hp =>
    gTot_mem_Ico_unit_of_even hEven (Finset.filter_subset _ _ hp)
  have hV₂_pos : 0 < V2 gTot P₂ := V2_pos fun p hp => (hwP₂ p hp).2
  have hgTrunc_ge : V2 gTot P₂ ≤ gTrunc gTot P₂ (2 * m) :=
    V2_le_gTrunc_of_even (even_two_mul m) hwP₂
  have hgTrunc_nn : 0 ≤ gTrunc gTot P₂ (2 * m) := le_trans hV₂_pos.le hgTrunc_ge
  have hgTrunc_le : gTrunc gTot P₂ (2 * m) ≤ V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m) := by
    have hR := RTrunc_bonfBlock_le_one_add_bonfTailErr (N := N) (z := z₀) (q1_cut := q1_cut)
      (p_star := p_star) (m := m) hEven
    have h := (div_le_iff₀ hV₂_pos).mp hR
    linarith
  have hVP'_nn : 0 ≤ sieveV gTot P' :=
    sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2
  have hT_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P' := by
    refine Finset.sum_nonneg fun k _ => ?_
    unfold T_sum
    refine Finset.sum_nonneg fun S hS => ?_
    have hSP : S ⊆ P' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    split_ifs
    · refine mul_nonneg (Finset.prod_nonneg fun p hp => (gTot_mem_unit_of_even hEven
        (Finset.filter_subset _ _ (hSP hp))).1)
        (sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven
          (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp))).2)
    · exact le_rfl
  constructor
  · have h1 : V2 gTot P₂ * sieveV gTot P' ≤
        gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P') :=
      mul_le_mul hgTrunc_ge (by linarith) hVP'_nn hgTrunc_nn
    have h2 := mul_le_mul_of_nonneg_left h1 hQ₁_nn
    linarith [show sieveV gTot Q₁ * V2 gTot P₂ * sieveV gTot P' =
        sieveV gTot Q₁ * (V2 gTot P₂ * sieveV gTot P') by ring,
      show sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P') =
        sieveV gTot Q₁ * (gTrunc gTot P₂ (2 * m) *
          (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P')) by ring]
  · have hW := bjs_T_sum_odd_ub_tp hEven hz₀ hDz hε0 hε validDecaySeq_const hMertens
    have hz1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by lia : 1 < z₀)
    have hs1 : 1 ≤ s₀ := by
      rw [show s₀ = Real.log D₀ / Real.log (z₀ : ℝ) from rfl, le_div_iff₀ (Real.log_pos hz1), one_mul]
      exact Real.log_le_log (by positivity) hDz
    have hF_nn : 0 ≤ buchstabF cBuchstab s₀ + ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀ := by
      have hF1 : 1 ≤ buchstabF cBuchstab s₀ := by
        simpa using BuchstabSwitching.External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF hs1 0
      have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε₁ := tsum_nonneg fun k =>
        tauBJS_nonneg hε0.le (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
      have hh_nn : 0 ≤ h_bjs s₀ := h_bjs_nonneg s₀
      have hE_nn : 0 ≤ ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀ := by positivity
      linarith
    have hcore :
        gTrunc gTot P₂ (2 * m) *
            (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P') ≤
          (V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
            (sieveV gTot P' *
              (buchstabF cBuchstab s₀ + ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀)) :=
      (mul_le_mul_of_nonneg_left hW hgTrunc_nn).trans
        (mul_le_mul_of_nonneg_right hgTrunc_le (mul_nonneg hVP'_nn hF_nn))
    have hmul := mul_le_mul_of_nonneg_left hcore hQ₁_nn
    have hL : sieveV gTot Q₁ * gTrunc gTot P₂ (2 * m) *
        (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P') =
      sieveV gTot Q₁ * (gTrunc gTot P₂ (2 * m) *
        (sieveV gTot P' + ∑ k ∈ Finset.Icc 1 P'.card, T_sum gTot (2 * k - 1) D₀ P')) := by ring
    have hR : sieveV gTot Q₁ * V2 gTot P₂ * sieveV gTot P' *
        ((1 + bonfTailErr q1_cut p_star m) *
          (buchstabF cBuchstab s₀ + ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀)) =
      sieveV gTot Q₁ * ((V2 gTot P₂ * (1 + bonfTailErr q1_cut p_star m)) *
        (sieveV gTot P' *
          (buchstabF cBuchstab s₀ + ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs s₀))) := by ring
    linarith

/-- **Two-Stage Bilinear Lower Sieve Specification**:
couples Stage 1 (`L₁`, `U₁` on `sievePrimes N z₀`) with Stage 2 (`DMinus D_L2`, `DPlus D_L2` on
`largeBlockPrimes N z z₀`) via `α⁺ β⁻ + α⁻ β⁺ - α⁺ β⁺`. -/
def twoStageLowerSieveSpec (N z₀ z q1_cut p_star m : ℕ)
    (hz₀ : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hEven : Even N) (hp_star : 2 ≤ p_star)
    (D₀ D_L2 : ℝ) (hD₀ : 1 < D₀) (hD_L2 : 1 ≤ D_L2) :
    BuchstabSwitchingK2.External.LowerSieveSpec N z :=
  let L₁ := bonfPreSievedLowerSieveSpec N z₀ q1_cut p_star m hq1 D₀ hD₀.le
  let D₁m := L₁.Dset
  let D₁p := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
  let P₂ := largeBlockPrimes N z z₀
  let D₂m := preSievedDset ∅ P₂ (DMinus D_L2)
  let D₂p := preSievedDset ∅ P₂ (DPlus D_L2)
  { Dset := ((D₁m ∪ D₁p) ×ˢ (D₂m ∪ D₂p)).image (fun x => x.1 * x.2)
    lam := bilinearLowerLam z₀ D₁m D₁p D₂m D₂p
    Dset_pos_cop := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      have h1pc : 1 ≤ d₁ ∧ Nat.Coprime N d₁ := by
        rcases Finset.mem_union.mp h1 with h1m | h1p
        · exact L₁.Dset_pos_cop d₁ h1m
        · have hp := (bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1p).2.1
          exact ⟨hp.1, hp.2.symm⟩
      have h2pc : 1 ≤ d₂ ∧ Nat.Coprime N d₂ := by
        have hP2_sub : P₂ ⊆ sievePrimes N z := Finset.filter_subset _ _
        rcases Finset.mem_union.mp h2 with h2m | h2p
        · rcases Finset.mem_image.mp h2m with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union]
          refine ⟨Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos,
            Nat.Coprime.prod_right fun p hp => ?_⟩
          have hsp := mem_sievePrimes_iff.mp (hP2_sub (hT hp))
          exact (hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2).symm
        · rcases Finset.mem_image.mp h2p with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union]
          refine ⟨Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos,
            Nat.Coprime.prod_right fun p hp => ?_⟩
          have hsp := mem_sievePrimes_iff.mp (hP2_sub (hT hp))
          exact (hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2).symm
      exact ⟨Nat.mul_pos h1pc.1 h2pc.1, h1pc.2.mul_right h2pc.2⟩
    Dset_smooth := by
      intro d hd r hr hrd
      rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      rcases hr.dvd_mul.mp hrd with hd1 | hd2
      · have hlt : r < z₀ := by
          rcases Finset.mem_union.mp h1 with h1m | h1p
          · exact L₁.Dset_smooth d₁ h1m r hr hd1
          · exact (bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1p).2.2.1 r hr hd1
        exact lt_of_lt_of_le hlt hz₀
      · have hP2_sub : P₂ ⊆ sievePrimes N z := Finset.filter_subset _ _
        rcases Finset.mem_union.mp h2 with h2m | h2p
        · rcases Finset.mem_image.mp h2m with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union] at hd2
          have hrm := prime_dvd_prod_mem hr (fun p hp => largeBlockPrimes_prime p (hT hp)) hd2
          exact (mem_sievePrimes_iff.mp (hP2_sub (hT hrm))).1
        · rcases Finset.mem_image.mp h2p with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union] at hd2
          have hrm := prime_dvd_prod_mem hr (fun p hp => largeBlockPrimes_prime p (hT hp)) hd2
          exact (mem_sievePrimes_iff.mp (hP2_sub (hT hrm))).1
    lam_abs := fun d _ => abs_bilinearLowerLam_le_one z₀ D₁m D₁p D₂m D₂p d
    lower_dom := by
      intro a
      have hA : ∀ d₁ ∈ D₁m ∪ D₁p, Squarefree d₁ ∧ 0 < d₁ ∧ ∀ p ∈ d₁.primeFactors, p < z₀ := by
        intro d₁ hd₁
        rcases Finset.mem_union.mp hd₁ with h1m | h1p
        · exact ⟨bonfPreSievedLowerSieveSpec_squarefree N z₀ q1_cut p_star m hq1 D₀ hD₀.le d₁ h1m,
            (L₁.Dset_pos_cop d₁ h1m).1, fun p hp =>
              L₁.Dset_smooth d₁ h1m p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1⟩
        · have hp := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1p
          exact ⟨hp.1, hp.2.1.1, fun p hpf =>
            hp.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1⟩
      have hB : ∀ d₂ ∈ D₂m ∪ D₂p, Squarefree d₂ ∧ 0 < d₂ ∧ ∀ p ∈ d₂.primeFactors, z₀ ≤ p := by
        intro d₂ hd₂
        have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
          simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
        rcases Finset.mem_union.mp hd₂ with h2m | h2p
        · have hsq := preSievedDset_squarefree hP2_pr (DMinus D_L2) d₂ h2m
          rcases Finset.mem_image.mp h2m with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union] at hsq ⊢
          refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
          have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
            (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
          exact (Finset.mem_filter.mp (hT hpm)).2
        · have hsq := preSievedDset_squarefree hP2_pr (DPlus D_L2) d₂ h2p
          rcases Finset.mem_image.mp h2p with ⟨⟨S, T⟩, hm2, rfl⟩
          have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
          have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
          subst hS; simp only [Finset.empty_union] at hsq ⊢
          refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
          have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
            (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
          exact (Finset.mem_filter.mp (hT hpm)).2
      rw [Finset.sum_image (mul_injOn_split hA hB), Finset.sum_product]
      set αm : ℝ := ∑ d₁ ∈ D₁m, if d₁ ∣ a then sqfreeMobiusLam d₁ else 0
      set αp : ℝ := ∑ d₁ ∈ D₁p, if d₁ ∣ a then sqfreeMobiusLam d₁ else 0
      set βm : ℝ := ∑ d₂ ∈ D₂m, if d₂ ∣ a then sqfreeMobiusLam d₂ else 0
      set βp : ℝ := ∑ d₂ ∈ D₂p, if d₂ ∣ a then sqfreeMobiusLam d₂ else 0
      have hfactor :
          (∑ d₁ ∈ D₁m ∪ D₁p, ∑ d₂ ∈ D₂m ∪ D₂p,
            if d₁ * d₂ ∣ a then bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) else 0) =
          αp * βm + αm * βp - αp * βp := by
        have hterm_eq : ∀ d₁ ∈ D₁m ∪ D₁p, ∀ d₂ ∈ D₂m ∪ D₂p,
            (if d₁ * d₂ ∣ a then bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) else 0) =
              (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (if d₂ ∈ D₂m then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0) +
              (if d₁ ∈ D₁m then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0) -
              (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0) := by
          intro d₁ hd₁ d₂ hd₂
          obtain ⟨h1sq, h1pos, h1f⟩ := hA d₁ hd₁
          obtain ⟨h2sq, h2pos, h2f⟩ := hB d₂ hd₂
          have hcop := coprime_of_pos_primeFactors_lt_ge h1pos h2pos h1f h2f
          have hsp := splitLo_mul_eq h1sq h2sq h1pos h2pos h1f h2f
          have hdvd : d₁ * d₂ ∣ a ↔ d₁ ∣ a ∧ d₂ ∣ a :=
            ⟨fun h => ⟨(dvd_mul_right d₁ d₂).trans h, (dvd_mul_left d₂ d₁).trans h⟩,
             fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
          unfold bilinearLowerLam
          rw [hsp.1, hsp.2, sqfreeMobiusLam_mul_of_coprime h1pos h2pos hcop]
          by_cases h1d : d₁ ∣ a <;> by_cases h2d : d₂ ∣ a <;>
            by_cases h1p : d₁ ∈ D₁p <;> by_cases h1m : d₁ ∈ D₁m <;>
            by_cases h2p : d₂ ∈ D₂p <;> by_cases h2m : d₂ ∈ D₂m <;>
            simp [hdvd, h1d, h2d, h1p, h1m, h2p, h2m]
        have hsum_congr :
            (∑ d₁ ∈ D₁m ∪ D₁p, ∑ d₂ ∈ D₂m ∪ D₂p,
              if d₁ * d₂ ∣ a then bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) else 0) =
            (∑ d₁ ∈ D₁m ∪ D₁p, (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0)) *
              (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂m then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) +
            (∑ d₁ ∈ D₁m ∪ D₁p, (if d₁ ∈ D₁m then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0)) *
              (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) -
            (∑ d₁ ∈ D₁m ∪ D₁p, (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0)) *
              (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) := by
          have h1 : ∀ d₁ ∈ D₁m ∪ D₁p,
              (∑ d₂ ∈ D₂m ∪ D₂p,
                if d₁ * d₂ ∣ a then bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) else 0) =
              (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂m then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) +
              (if d₁ ∈ D₁m then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) -
              (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) *
                (∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0)) := by
            intro d₁ hd₁
            rw [Finset.sum_congr rfl (hterm_eq d₁ hd₁), Finset.sum_sub_distrib,
              Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        rw [hsum_congr]
        have hsub1p : ∑ d₁ ∈ D₁m ∪ D₁p, (if d₁ ∈ D₁p then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) = αp := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_right]
        have hsub1m : ∑ d₁ ∈ D₁m ∪ D₁p, (if d₁ ∈ D₁m then (if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) else 0) = αm := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_left]
        have hsub2p : ∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂p then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0) = βp := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_right]
        have hsub2m : ∑ d₂ ∈ D₂m ∪ D₂p, (if d₂ ∈ D₂m then (if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) else 0) = βm := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr Finset.subset_union_left]
        rw [hsub1p, hsub1m, hsub2p, hsub2m]
      rw [hfactor]
      set I₁ : ℝ := if ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0
      set I₂ : ℝ := if P₂.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0
      have hα_lo : αm ≤ I₁ := L₁.lower_dom a
      have hα_hi : I₁ ≤ αp := bonfPreSievedUpperSingle_dom hq1 hD₀.le a
      have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
        simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
      have hP2_pos : ∀ p ∈ P₂.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
        (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
      have hβm_eq : βm = ∑ T ∈ (P₂.filter (fun p => p ∣ a)).powerset.filter (DMinus D_L2),
          (-1 : ℝ) ^ T.card := by
        dsimp [βm, D₂m]
        rw [preSieved_divisibility_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DMinus D_L2) a]
        simp
      have hβp_eq : βp = ∑ T ∈ (P₂.filter (fun p => p ∣ a)).powerset.filter (DPlus D_L2),
          (-1 : ℝ) ^ T.card := by
        dsimp [βp, D₂p]
        rw [preSieved_divisibility_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DPlus D_L2) a]
        simp
      have hβ_lo : βm ≤ I₂ := by
        rw [hβm_eq]
        have hri := rosser_iwaniec_pointwise_lower (P₂.filter (fun p => p ∣ a)) D_L2 hP2_pos hD_L2
        have hcast := Int.cast_le (R := ℝ).mpr hri
        push_cast at hcast
        simpa [I₂, apply_ite (Int.cast : ℤ → ℝ)] using hcast
      have hβ_hi : I₂ ≤ βp := by
        rw [hβp_eq]
        exact rosser_iwaniec_pointwise_upper (P₂.filter (fun p => p ∣ a)) D_L2 hP2_pos hD_L2
      have hI₁_nn : 0 ≤ I₁ := by dsimp [I₁]; split_ifs <;> norm_num
      have hI₂_nn : 0 ≤ I₂ := by dsimp [I₂]; split_ifs <;> norm_num
      have hbilin := BuchstabSwitchingK2.bonf_bilinear_lower_real hI₁_nn hI₂_nn hα_lo hα_hi hβ_lo hβ_hi
      have hiff : (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
          (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ∧ P₂.filter (fun p => p ∣ a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        constructor
        · intro h
          refine ⟨fun r hr hpr hnd => h r (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hz₀)) hpr hnd,
            fun p hp => ?_⟩
          have hm := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)
          exact h p (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2
        · rintro ⟨h1, h2⟩ r hr hpr hnd
          have hmem : r ∈ sievePrimes N z := mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hnd⟩
          rw [← sievePrimes_split_z0 hz₀] at hmem
          rcases Finset.mem_union.mp hmem with h1m | h2m
          · exact h1 r (Finset.mem_range.mpr (mem_sievePrimes_iff.mp h1m).1) hpr hnd
          · exact h2 h2m
      have hprod : I₁ * I₂ =
          if ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0 := by
        dsimp [I₁, I₂]
        by_cases hA : ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a <;>
          by_cases hB : P₂.filter (fun p => p ∣ a) = ∅
        · have hC : ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a := hiff.mpr ⟨hA, hB⟩
          rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hB (hiff.mp h).2
          rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
          rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, zero_mul]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, zero_mul]
      linarith }

/-- **Two-Stage Bilinear Upper Sub-Sieve Family**:
couples Stage 1 (`U₁` on `sievePrimes N z₀`) with Stage 2 (`DPlus (D_U2 q)` on
`largeBlockPrimes N z z₀`) via `α⁺ β⁺`. -/
def twoStageUpperSubSieveFamily (N z₀ z y q1_cut p_star m : ℕ)
    (hz₀ : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hEven : Even N) (hp_star : 2 ≤ p_star)
    (D₀ : ℝ) (hD₀ : 1 < D₀)
    (D_U2 : ℕ → ℝ) (hD_U2 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_U2 q) :
    BuchstabSwitchingK2.External.UpperSubSieveFamily N z y :=
  let D₁p := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
  let P₂ := largeBlockPrimes N z z₀
  { Dset := fun q => (D₁p ×ˢ preSievedDset ∅ P₂ (DPlus (D_U2 q))).image (fun x => x.1 * x.2)
    lam := fun _ => sqfreeMobiusLam
    Dset_pos_cop := by
      intro q _ d hd
      rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      have h1pc := (bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1).2.1
      have hP2_sub : P₂ ⊆ sievePrimes N z := Finset.filter_subset _ _
      rcases Finset.mem_image.mp h2 with ⟨⟨S, T⟩, hm2, rfl⟩
      have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
      have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
      subst hS; simp only [Finset.empty_union]
      have h2pc : 1 ≤ ∏ p ∈ T, p ∧ Nat.Coprime N (∏ p ∈ T, p) := by
        refine ⟨Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos,
          Nat.Coprime.prod_right fun p hp => ?_⟩
        have hsp := mem_sievePrimes_iff.mp (hP2_sub (hT hp))
        exact (hsp.2.1.coprime_iff_not_dvd.mpr hsp.2.2).symm
      exact ⟨Nat.mul_pos h1pc.1 h2pc.1, h1pc.2.symm.mul_right h2pc.2⟩
    Dset_smooth := by
      intro q _ d hd r hr hrd
      rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
      rcases hr.dvd_mul.mp hrd with hd1 | hd2
      · exact lt_of_lt_of_le
          ((bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1).2.2.1 r hr hd1) hz₀
      · have hP2_sub : P₂ ⊆ sievePrimes N z := Finset.filter_subset _ _
        rcases Finset.mem_image.mp h2 with ⟨⟨S, T⟩, hm2, rfl⟩
        have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
        have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
        subst hS; simp only [Finset.empty_union] at hd2
        have hrm := prime_dvd_prod_mem hr (fun p hp => largeBlockPrimes_prime p (hT hp)) hd2
        exact (mem_sievePrimes_iff.mp (hP2_sub (hT hrm))).1
    lam_abs := fun _ _ d _ => abs_sqfreeMobiusLam_le_one d
    upper_dom := by
      intro q hq a
      set D₂p := preSievedDset ∅ P₂ (DPlus (D_U2 q))
      have hA : ∀ d₁ ∈ D₁p, Squarefree d₁ ∧ 0 < d₁ ∧ ∀ p ∈ d₁.primeFactors, p < z₀ := fun d₁ hd₁ => by
        have hp := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ hd₁
        exact ⟨hp.1, hp.2.1.1, fun p hpf =>
          hp.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1⟩
      have hB : ∀ d₂ ∈ D₂p, Squarefree d₂ ∧ 0 < d₂ ∧ ∀ p ∈ d₂.primeFactors, z₀ ≤ p := by
        intro d₂ hd₂
        have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
          simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
        have hsq := preSievedDset_squarefree hP2_pr (DPlus (D_U2 q)) d₂ hd₂
        rcases Finset.mem_image.mp hd₂ with ⟨⟨S, T⟩, hm2, rfl⟩
        have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
        have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
        subst hS; simp only [Finset.empty_union] at hsq ⊢
        refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
        have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
          (fun r hr => largeBlockPrimes_prime r (hT hr)) (Nat.mem_primeFactors.mp hpf).2.1
        exact (Finset.mem_filter.mp (hT hpm)).2
      rw [Finset.sum_image (mul_injOn_split hA hB), Finset.sum_product]
      have hfactor :
          (∑ d₁ ∈ D₁p, ∑ d₂ ∈ D₂p, if d₁ * d₂ ∣ a then sqfreeMobiusLam (d₁ * d₂) else 0) =
          (∑ d₁ ∈ D₁p, if d₁ ∣ a then sqfreeMobiusLam d₁ else 0) *
            (∑ d₂ ∈ D₂p, if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
        obtain ⟨_, h1pos, h1f⟩ := hA d₁ hd₁
        obtain ⟨_, h2pos, h2f⟩ := hB d₂ hd₂
        have hcop := coprime_of_pos_primeFactors_lt_ge h1pos h2pos h1f h2f
        have hdvd : d₁ * d₂ ∣ a ↔ d₁ ∣ a ∧ d₂ ∣ a :=
          ⟨fun h => ⟨(dvd_mul_right d₁ d₂).trans h, (dvd_mul_left d₂ d₁).trans h⟩,
           fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        rw [sqfreeMobiusLam_mul_of_coprime h1pos h2pos hcop]
        by_cases h1d : d₁ ∣ a <;> by_cases h2d : d₂ ∣ a <;> simp [hdvd, h1d, h2d]
      rw [hfactor]
      set I₁ : ℝ := if ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0
      set I₂ : ℝ := if P₂.filter (fun p => p ∣ a) = ∅ then (1 : ℝ) else 0
      have hα_hi : I₁ ≤ ∑ d₁ ∈ D₁p, if d₁ ∣ a then sqfreeMobiusLam d₁ else 0 :=
        bonfPreSievedUpperSingle_dom hq1 hD₀.le a
      have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
        simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
      have hP2_pos : ∀ p ∈ P₂.filter (fun p => p ∣ a), 1 ≤ p := fun p hp =>
        (largeBlockPrimes_prime p (Finset.filter_subset _ _ hp)).pos
      have hβ_hi : I₂ ≤ ∑ d₂ ∈ D₂p, if d₂ ∣ a then sqfreeMobiusLam d₂ else 0 := by
        have hrew : (∑ d₂ ∈ D₂p, if d₂ ∣ a then sqfreeMobiusLam d₂ else 0) =
            ∑ T ∈ (P₂.filter (fun p => p ∣ a)).powerset.filter (DPlus (D_U2 q)), (-1 : ℝ) ^ T.card := by
          dsimp [D₂p]
          rw [preSieved_divisibility_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DPlus (D_U2 q)) a]
          simp
        rw [hrew]
        exact rosser_iwaniec_pointwise_upper (P₂.filter (fun p => p ∣ a)) (D_U2 q) hP2_pos (hD_U2 q hq)
      have hI₁_nn : 0 ≤ I₁ := by dsimp [I₁]; split_ifs <;> norm_num
      have hI₂_nn : 0 ≤ I₂ := by dsimp [I₂]; split_ifs <;> norm_num
      have hbilin := BuchstabSwitchingK2.bonf_bilinear_upper_real hI₁_nn hI₂_nn hα_hi hβ_hi
      have hiff : (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ↔
          (∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a) ∧ P₂.filter (fun p => p ∣ a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        constructor
        · intro h
          refine ⟨fun r hr hpr hnd => h r (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) hz₀)) hpr hnd,
            fun p hp => ?_⟩
          have hm := mem_sievePrimes_iff.mp (Finset.filter_subset _ _ hp)
          exact h p (Finset.mem_range.mpr hm.1) hm.2.1 hm.2.2
        · rintro ⟨h1, h2⟩ r hr hpr hnd
          have hmem : r ∈ sievePrimes N z := mem_sievePrimes_iff.mpr ⟨Finset.mem_range.mp hr, hpr, hnd⟩
          rw [← sievePrimes_split_z0 hz₀] at hmem
          rcases Finset.mem_union.mp hmem with h1m | h2m
          · exact h1 r (Finset.mem_range.mpr (mem_sievePrimes_iff.mp h1m).1) hpr hnd
          · exact h2 h2m
      have hprod : I₁ * I₂ =
          if ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a then (1 : ℝ) else 0 := by
        dsimp [I₁, I₂]
        by_cases hA : ∀ r ∈ Finset.range z₀, r.Prime → ¬ r ∣ N → ¬ r ∣ a <;>
          by_cases hB : P₂.filter (fun p => p ∣ a) = ∅
        · have hC : ∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a := hiff.mpr ⟨hA, hB⟩
          rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, mul_one]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hB (hiff.mp h).2
          rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, mul_zero]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
          rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, zero_mul]
        · have hC : ¬ (∀ r ∈ Finset.range z, r.Prime → ¬ r ∣ N → ¬ r ∣ a) := fun h => hA (hiff.mp h).1
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, zero_mul]
      linarith }

/-- Squarefree & support bounds for `twoStageLowerSieveSpec`. -/
theorem twoStageLowerSieveSpec_squarefree_and_le {N z₀ z q1_cut p_star m : ℕ}
    (hz₀ : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hEven : Even N) (hp_star : 2 ≤ p_star)
    {D₀ D_L2 D_A : ℝ} (hD₀ : 1 < D₀) (hz₀D₀ : (z₀ : ℝ) ≤ D₀)
    (hD_L2 : 1 < D_L2) (hzDL2 : (z : ℝ) ≤ D_L2)
    (hprod : ((bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) * D₀) * D_L2 ≤ D_A) :
    let L := twoStageLowerSieveSpec N z₀ z q1_cut p_star m hz₀ hq1 hEven hp_star D₀ D_L2 hD₀ hD_L2.le
    (∀ d ∈ L.Dset, Squarefree d) ∧ (∀ d ∈ L.Dset, (d : ℝ) ≤ D_A) := by
  intro L
  set L₁ := bonfPreSievedLowerSieveSpec N z₀ q1_cut p_star m hq1 D₀ hD₀.le
  set D₁m := L₁.Dset
  set D₁p := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
  set P₂ := largeBlockPrimes N z z₀
  set D₂m := preSievedDset ∅ P₂ (DMinus D_L2)
  set D₂p := preSievedDset ∅ P₂ (DPlus D_L2)
  have hcap_mono : (bonfDivisorCap q1_cut p_star (2 * m) : ℝ) ≤
      (bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) := by
    unfold bonfDivisorCap
    have hnat : oddPrimorial q1_cut * (p_star - 1) ^ (2 * m) ≤
        oddPrimorial q1_cut * (p_star - 1) ^ (2 * m + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by lia) (by lia))
    exact_mod_cast hnat
  have h1_props : ∀ d₁ ∈ D₁m ∪ D₁p,
      Squarefree d₁ ∧ 0 < d₁ ∧ (∀ p ∈ d₁.primeFactors, p < z₀) ∧
        (d₁ : ℝ) ≤ (bonfDivisorCap q1_cut p_star (2 * m + 1) : ℝ) * D₀ := by
    intro d₁ hd₁
    rcases Finset.mem_union.mp hd₁ with h1m | h1p
    · exact ⟨bonfPreSievedLowerSieveSpec_squarefree N z₀ q1_cut p_star m hq1 D₀ hD₀.le d₁ h1m,
        (L₁.Dset_pos_cop d₁ h1m).1,
        fun p hpf => L₁.Dset_smooth d₁ h1m p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1,
        bonfPreSievedLowerSieveSpec_le hEven hq1 hp_star hD₀ hz₀D₀ le_rfl d₁ h1m⟩
    · have hp := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1p
      refine ⟨hp.1, hp.2.1.1,
        fun p hpf => hp.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1,
        hp.2.2.2.trans (mul_le_mul_of_nonneg_right hcap_mono (by linarith))⟩
  have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
    simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
  have h2_props : ∀ d₂ ∈ D₂m ∪ D₂p,
      Squarefree d₂ ∧ 0 < d₂ ∧ (∀ p ∈ d₂.primeFactors, z₀ ≤ p) ∧ (d₂ : ℝ) ≤ D_L2 := by
    intro d₂ hd₂
    rcases Finset.mem_union.mp hd₂ with h2m | h2p
    · have hsq := preSievedDset_squarefree hP2_pr (DMinus D_L2) d₂ h2m
      rcases Finset.mem_image.mp h2m with ⟨⟨S, T⟩, hm2, rfl⟩
      have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
      have hTf := Finset.mem_filter.mp (Finset.mem_product.mp hm2).2
      have hT : T ⊆ P₂ := Finset.mem_powerset.mp hTf.1
      subst hS; simp only [Finset.empty_union] at hsq ⊢
      have hlt : ∀ p ∈ T, (p : ℝ) < D_L2 := fun p hp =>
        lt_of_lt_of_le (by exact_mod_cast (mem_sievePrimes_iff.mp (Finset.filter_subset _ _ (hT hp))).1) hzDL2
      have hT_lt : (∏ p ∈ T, (p : ℝ)) < D_L2 := DMinus_prod_lt D_L2 T hD_L2 hTf.2 (fun _ => hlt)
      refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_,
        by simpa [Nat.cast_prod] using hT_lt.le⟩
      have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
        (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
      exact (Finset.mem_filter.mp (hT hpm)).2
    · have hsq := preSievedDset_squarefree hP2_pr (DPlus D_L2) d₂ h2p
      rcases Finset.mem_image.mp h2p with ⟨⟨S, T⟩, hm2, rfl⟩
      have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
      have hTf := Finset.mem_filter.mp (Finset.mem_product.mp hm2).2
      have hT : T ⊆ P₂ := Finset.mem_powerset.mp hTf.1
      subst hS; simp only [Finset.empty_union] at hsq ⊢
      have hT_lt : (∏ p ∈ T, (p : ℝ)) < D_L2 := DPlus_prod_lt D_L2 T hD_L2 hTf.2
      refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_,
        by simpa [Nat.cast_prod] using hT_lt.le⟩
      have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
        (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
      exact (Finset.mem_filter.mp (hT hpm)).2
  constructor
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    obtain ⟨h1sq, h1pos, h1f, _⟩ := h1_props d₁ h1
    obtain ⟨h2sq, h2pos, h2f, _⟩ := h2_props d₂ h2
    exact (Nat.squarefree_mul (coprime_of_pos_primeFactors_lt_ge h1pos h2pos h1f h2f)).mpr ⟨h1sq, h2sq⟩
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    obtain ⟨_, _, _, h1le⟩ := h1_props d₁ h1
    obtain ⟨_, _, _, h2le⟩ := h2_props d₂ h2
    rw [Nat.cast_mul]
    exact (mul_le_mul h1le h2le (Nat.cast_nonneg _) (by positivity)).trans hprod

/-- Squarefree & support bounds for `twoStageUpperSubSieveFamily`. -/
theorem twoStageUpperSubSieveFamily_squarefree_and_le {N z₀ z y q1_cut p_star m : ℕ}
    (hz₀ : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hEven : Even N) (hp_star : 2 ≤ p_star)
    {D₀ D_A : ℝ} {D_U2 : ℕ → ℝ} (hD₀ : 1 < D₀)
    (hD_U2 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_U2 q)
    (hprod : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (q : ℝ) * (((bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D₀) * D_U2 q) ≤ D_A) :
    let U := twoStageUpperSubSieveFamily N z₀ z y q1_cut p_star m hz₀ hq1 hEven hp_star D₀ hD₀ D_U2
      (fun q hq => (hD_U2 q hq).le)
    (∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, ∀ d ∈ U.Dset q, Squarefree d) ∧
      (∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, ∀ d ∈ U.Dset q, ((q * d : ℕ) : ℝ) ≤ D_A) := by
  intro U
  set P₂ := largeBlockPrimes N z z₀
  have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
    simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
  constructor
  · intro q hq d hd
    dsimp only [U, twoStageUpperSubSieveFamily] at hd
    rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    have hp1 := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1
    have hsq2 := preSievedDset_squarefree hP2_pr (DPlus (D_U2 q)) d₂ h2
    rcases Finset.mem_image.mp h2 with ⟨⟨S, T⟩, hm2, rfl⟩
    have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
    have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
    subst hS; simp only [Finset.empty_union] at hsq2 ⊢
    have hpos2 : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos
    have hcop := coprime_of_pos_primeFactors_lt_ge hp1.2.1.1 hpos2
      (fun p hpf => hp1.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1)
      (fun p hpf => by
        have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
          (fun r hr => largeBlockPrimes_prime r (hT hr)) (Nat.mem_primeFactors.mp hpf).2.1
        exact (Finset.mem_filter.mp (hT hpm)).2)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp1.1, hsq2⟩
  · intro q hq d hd
    dsimp only [U, twoStageUpperSubSieveFamily] at hd
    rcases Finset.mem_image.mp hd with ⟨⟨d₁, d₂⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
    have h1le := (bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1).2.2.2
    rcases Finset.mem_image.mp h2 with ⟨⟨S, T⟩, hm2, rfl⟩
    have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
    have hTf := Finset.mem_filter.mp (Finset.mem_product.mp hm2).2
    subst hS; simp only [Finset.empty_union]
    have h2le : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D_U2 q := by
      simpa [Nat.cast_prod] using (DPlus_prod_lt (D_U2 q) T (hD_U2 q hq) hTf.2).le
    rw [Nat.cast_mul, Nat.cast_mul]
    have hdle : (d₁ : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ) ≤
        ((bonfDivisorCap q1_cut p_star (2 * m) : ℝ) * D₀) * D_U2 q :=
      mul_le_mul h1le h2le (Nat.cast_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hdle (Nat.cast_nonneg q)).trans (hprod q hq)

/-- **Two-Stage Lower-Sieve BJS Totient Main-Term Bound**:
combines Stage 1 on `[3, z₀)` (`ε₁`) and Stage 2 on `[z₀, z)` (`ε₂`) cleanly into
`VN N z * (buchstabf cBuchstab s_L - err_L) ≤ ∑ d ∈ L.Dset, L.lam d / φ(d)`. -/
theorem twoStageLower_totient_sum_ge_bjs {N z₀ z q1_cut p_star m : ℕ}
    {D₀ D_L2 ε₁ ε₂ err₁_L err₁_U err₂_L err₂_U : ℝ}
    (hEven : Even N) (hz₀2 : 2 ≤ z₀) (hz₀z : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hp_star : 2 ≤ p_star)
    (hD₀z : (z₀ : ℝ) ^ 2 ≤ D₀) (hDL2z : (z : ℝ) ^ 2 ≤ D_L2)
    (hε1_0 : 0 < ε₁) (hε1 : ε₁ ≤ 1 / 74) (hε2_0 : 0 < ε₂) (hε2 : ε₂ ≤ 1 / 74)
    (hM1 : AllLevelsMertensCond gTot (largeBlockPrimes N z₀ p_star) (1 + ε₁))
    (hM2 : AllLevelsMertensCond gTot (largeBlockPrimes N z z₀) (1 + ε₂))
    (hf0_nn : 0 ≤ buchstabf cBuchstab (Real.log D₀ / Real.log (z₀ : ℝ)) -
      ε₁ * C2_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs (Real.log D₀ / Real.log (z₀ : ℝ)))
    (herr1L : (1 - buchstabf cBuchstab (Real.log D₀ / Real.log (z₀ : ℝ))) +
      ε₁ * C2_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs (Real.log D₀ / Real.log (z₀ : ℝ)) +
      bonfTailErr q1_cut p_star m *
        (buchstabF cBuchstab (Real.log D₀ / Real.log (z₀ : ℝ)) +
          ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs (Real.log D₀ / Real.log (z₀ : ℝ))) ≤ err₁_L)
    (herr1U : (1 + bonfTailErr q1_cut p_star m) *
        (buchstabF cBuchstab (Real.log D₀ / Real.log (z₀ : ℝ)) +
          ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs (Real.log D₀ / Real.log (z₀ : ℝ))) - 1 ≤ err₁_U)
    (herr2L : ε₂ * C2_bjs constDecaySeq ε₂ * Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ)) ≤ err₂_L)
    (herr2U : ε₂ * C1_bjs constDecaySeq ε₂ * Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ)) ≤ err₂_U)
    (herr1_nn : 0 ≤ err₁_U + err₁_L)
    (hf2_nn : 0 ≤ buchstabf cBuchstab (Real.log D_L2 / Real.log (z : ℝ)) - err₂_L) :
    let hD₀ : 1 < D₀ := by
      have hz1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by lia : 1 < z₀)
      nlinarith
    let hD_L2 : 1 ≤ D_L2 := by
      have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
      nlinarith
    let L := twoStageLowerSieveSpec N z₀ z q1_cut p_star m hz₀z hq1 hEven hp_star D₀ D_L2 hD₀ hD_L2
    let s_L := Real.log D_L2 / Real.log (z : ℝ)
    BuchstabSwitching.External.VN N z *
        ((buchstabf cBuchstab s_L - err₂_L) -
          (err₁_U + err₁_L) * (buchstabF cBuchstab s_L + err₂_U)) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) := by
  intro hD₀ hD_L2 L s_L
  set L₁ := bonfPreSievedLowerSieveSpec N z₀ q1_cut p_star m hq1 D₀ hD₀.le
  set D₁m := L₁.Dset
  set D₁p := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
  set P₂ := largeBlockPrimes N z z₀
  set D₂m := preSievedDset ∅ P₂ (DMinus D_L2)
  set D₂p := preSievedDset ∅ P₂ (DPlus D_L2)
  have hA : ∀ d₁ ∈ D₁m ∪ D₁p, Squarefree d₁ ∧ 0 < d₁ ∧ ∀ p ∈ d₁.primeFactors, p < z₀ := by
    intro d₁ hd₁
    rcases Finset.mem_union.mp hd₁ with h1m | h1p
    · exact ⟨bonfPreSievedLowerSieveSpec_squarefree N z₀ q1_cut p_star m hq1 D₀ hD₀.le d₁ h1m,
        (L₁.Dset_pos_cop d₁ h1m).1,
        fun p hpf => L₁.Dset_smooth d₁ h1m p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1⟩
    · have hp := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ h1p
      exact ⟨hp.1, hp.2.1.1,
        fun p hpf => hp.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1⟩
  have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
    simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
  have hB : ∀ d₂ ∈ D₂m ∪ D₂p, Squarefree d₂ ∧ 0 < d₂ ∧ ∀ p ∈ d₂.primeFactors, z₀ ≤ p := by
    intro d₂ hd₂
    rcases Finset.mem_union.mp hd₂ with h2m | h2p
    · have hsq := preSievedDset_squarefree hP2_pr (DMinus D_L2) d₂ h2m
      rcases Finset.mem_image.mp h2m with ⟨⟨S, T⟩, hm2, rfl⟩
      have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
      have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
      subst hS; simp only [Finset.empty_union] at hsq ⊢
      refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
      have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
        (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
      exact (Finset.mem_filter.mp (hT hpm)).2
    · have hsq := preSievedDset_squarefree hP2_pr (DPlus D_L2) d₂ h2p
      rcases Finset.mem_image.mp h2p with ⟨⟨S, T⟩, hm2, rfl⟩
      have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
      have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
      subst hS; simp only [Finset.empty_union] at hsq ⊢
      refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
      have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
        (fun q hq => largeBlockPrimes_prime q (hT hq)) (Nat.mem_primeFactors.mp hpf).2.1
      exact (Finset.mem_filter.mp (hT hpm)).2
  set W1m : ℝ := ∑ d₁ ∈ D₁m, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ)
  set W1p : ℝ := ∑ d₁ ∈ D₁p, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ)
  set W2m : ℝ := ∑ d₂ ∈ D₂m, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ)
  set W2p : ℝ := ∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ)
  have hsum_eq : (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) =
      W1p * W2m - (W1p - W1m) * W2p := by
    change (∑ d ∈ ((D₁m ∪ D₁p) ×ˢ (D₂m ∪ D₂p)).image (fun x => x.1 * x.2),
      bilinearLowerLam z₀ D₁m D₁p D₂m D₂p d / (Nat.totient d : ℝ)) = _
    rw [Finset.sum_image (mul_injOn_split hA hB), Finset.sum_product]
    have hterm : ∀ d₁ ∈ D₁m ∪ D₁p, ∀ d₂ ∈ D₂m ∪ D₂p,
        bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) / (Nat.totient (d₁ * d₂) : ℝ) =
          (if d₁ ∈ D₁p then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
            (if d₂ ∈ D₂m then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) +
          (if d₁ ∈ D₁m then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
            (if d₂ ∈ D₂p then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) -
          (if d₁ ∈ D₁p then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
            (if d₂ ∈ D₂p then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) := by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨h1sq, h1pos, h1f⟩ := hA d₁ hd₁
      obtain ⟨h2sq, h2pos, h2f⟩ := hB d₂ hd₂
      have hcop := coprime_of_pos_primeFactors_lt_ge h1pos h2pos h1f h2f
      have hsp := splitLo_mul_eq h1sq h2sq h1pos h2pos h1f h2f
      unfold bilinearLowerLam
      rw [hsp.1, hsp.2, sqfreeMobiusLam_mul_of_coprime h1pos h2pos hcop,
        Nat.totient_mul hcop, Nat.cast_mul]
      by_cases h1p : d₁ ∈ D₁p <;> by_cases h1m : d₁ ∈ D₁m <;>
        by_cases h2p : d₂ ∈ D₂p <;> by_cases h2m : d₂ ∈ D₂m <;>
        simp [h1p, h1m, h2p, h2m] <;> ring
    have h1 : ∀ d₁ ∈ D₁m ∪ D₁p,
        (∑ d₂ ∈ D₂m ∪ D₂p,
          bilinearLowerLam z₀ D₁m D₁p D₂m D₂p (d₁ * d₂) / (Nat.totient (d₁ * d₂) : ℝ)) =
        (if d₁ ∈ D₁p then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
          (∑ d₂ ∈ D₂m ∪ D₂p, if d₂ ∈ D₂m then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) +
        (if d₁ ∈ D₁m then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
          (∑ d₂ ∈ D₂m ∪ D₂p, if d₂ ∈ D₂p then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) -
        (if d₁ ∈ D₁p then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) *
          (∑ d₂ ∈ D₂m ∪ D₂p, if d₂ ∈ D₂p then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) := by
      intro d₁ hd₁
      rw [Finset.sum_congr rfl (hterm d₁ hd₁), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h1p : (∑ d₁ ∈ D₁m ∪ D₁p, if d₁ ∈ D₁p then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) = W1p := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
    have h1m : (∑ d₁ ∈ D₁m ∪ D₁p, if d₁ ∈ D₁m then sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) else 0) = W1m := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
    have h2p : (∑ d₂ ∈ D₂m ∪ D₂p, if d₂ ∈ D₂p then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) = W2p := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
    have h2m : (∑ d₂ ∈ D₂m ∪ D₂p, if d₂ ∈ D₂m then sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) else 0) = W2m := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
    rw [h1p, h1m, h2p, h2m]; ring
  rw [hsum_eq, VN_eq_VN_mul_sieveV_large hz₀z]
  have hVN0_nn : 0 ≤ BuchstabSwitching.External.VN N z₀ := by
    rw [← sieveV_gTot_sievePrimes_eq_VN]
    exact sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven hp).2
  have hVP2_nn : 0 ≤ sieveV gTot P₂ :=
    sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2
  have hz₀_1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by lia : 1 < z₀)
  have hD₀z1 : (z₀ : ℝ) ≤ D₀ := by nlinarith
  have hU1_bds := bonfPreSievedUpperSingle_totient_bounds (q1_cut := q1_cut) (p_star := p_star)
    (m := m) hEven hz₀2 hq1 hD₀z1 hε1_0 hε1 hM1
  have hL1_bd := bonfPreSievedLower_totient_sum_ge_bjs_const (q1_cut := q1_cut) (p_star := p_star)
    (m := m) hEven hz₀2 hq1 hD₀z hε1_0 hε1 hM1 hf0_nn
  have hW1p_ge : BuchstabSwitching.External.VN N z₀ ≤ W1p := hU1_bds.1
  have hW1p_le : W1p ≤ BuchstabSwitching.External.VN N z₀ * (1 + err₁_U) :=
    hU1_bds.2.trans (mul_le_mul_of_nonneg_left (by linarith) hVN0_nn)
  have hW1m_ge : BuchstabSwitching.External.VN N z₀ * (1 - err₁_L) ≤ W1m :=
    (mul_le_mul_of_nonneg_left (by linarith) hVN0_nn).trans hL1_bd
  have hdiff_le : W1p - W1m ≤ BuchstabSwitching.External.VN N z₀ * (err₁_U + err₁_L) := by linarith
  have hP2_pos : ∀ p ∈ P₂, 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  have hz2 : 2 ≤ z := le_trans hz₀2 hz₀z
  have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
  have hDL2z1 : (z : ℝ) ≤ D_L2 := by nlinarith
  have hW2m_eq : W2m = sieveV gTot P₂ - ∑ k ∈ Finset.Icc 1 P₂.card, T_sum gTot (2 * k) D_L2 P₂ := by
    dsimp [W2m, D₂m]
    rw [preSieved_totient_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DMinus D_L2),
      ri_main_term_lower_eq gTot D_L2 P₂ hP2_pos]
    simp [sieveV]
  have hW2p_eq : W2p = sieveV gTot P₂ + ∑ k ∈ Finset.Icc 1 P₂.card, T_sum gTot (2 * k - 1) D_L2 P₂ := by
    dsimp [W2p, D₂p]
    rw [preSieved_totient_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DPlus D_L2),
      ri_main_term_upper_eq gTot D_L2 P₂ hP2_pos]
    simp [sieveV]
  have hW2m_ge : sieveV gTot P₂ * (buchstabf cBuchstab s_L - err₂_L) ≤ W2m := by
    rw [hW2m_eq]
    exact (mul_le_mul_of_nonneg_left (by linarith) hVP2_nn).trans
      (bjs_T_sum_even_ub_tp hEven hz2 hDL2z hε2_0 hε2 validDecaySeq_const hM2)
  have hW2p_le : W2p ≤ sieveV gTot P₂ * (buchstabF cBuchstab s_L + err₂_U) := by
    rw [hW2p_eq]
    exact (bjs_T_sum_odd_ub_tp hEven hz2 hDL2z1 hε2_0 hε2 validDecaySeq_const hM2).trans
      (mul_le_mul_of_nonneg_left (by linarith) hVP2_nn)
  have hW2p_nn : 0 ≤ W2p := by
    rw [hW2p_eq]
    refine add_nonneg hVP2_nn (Finset.sum_nonneg fun k _ => ?_)
    unfold T_sum
    refine Finset.sum_nonneg fun S hS => ?_
    have hSP : S ⊆ P₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    split_ifs
    · refine mul_nonneg (Finset.prod_nonneg fun p hp => (gTot_mem_unit_of_even hEven
        (Finset.filter_subset _ _ (hSP hp))).1)
        (sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven
          (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp))).2)
    · exact le_rfl
  have hW2m_nn : 0 ≤ W2m := le_trans (mul_nonneg hVP2_nn hf2_nn) hW2m_ge
  have hterm1 : BuchstabSwitching.External.VN N z₀ * (sieveV gTot P₂ * (buchstabf cBuchstab s_L - err₂_L)) ≤
      W1p * W2m :=
    mul_le_mul hW1p_ge hW2m_ge (mul_nonneg hVP2_nn hf2_nn) (le_trans hVN0_nn hW1p_ge)
  have hterm2 : (W1p - W1m) * W2p ≤
      (BuchstabSwitching.External.VN N z₀ * (err₁_U + err₁_L)) *
        (sieveV gTot P₂ * (buchstabF cBuchstab s_L + err₂_U)) :=
    (mul_le_mul_of_nonneg_right hdiff_le hW2p_nn).trans
      (mul_le_mul_of_nonneg_left hW2p_le (mul_nonneg hVN0_nn herr1_nn))
  have hlhs : (BuchstabSwitching.External.VN N z₀ * sieveV gTot P₂) *
      ((buchstabf cBuchstab s_L - err₂_L) -
        (err₁_U + err₁_L) * (buchstabF cBuchstab s_L + err₂_U)) =
      BuchstabSwitching.External.VN N z₀ * (sieveV gTot P₂ * (buchstabf cBuchstab s_L - err₂_L)) -
      (BuchstabSwitching.External.VN N z₀ * (err₁_U + err₁_L)) *
        (sieveV gTot P₂ * (buchstabF cBuchstab s_L + err₂_U)) := by ring
  rw [hlhs]
  linarith

/-- **Two-Stage Upper-Sieve BJS Shifted Totient Bound** (additive form ready for
`BuchstabQuadrature1p2.combined_L_sub_half_U_lower`). -/
theorem twoStageUpper_totient_sum_le_bjs_additive {N z₀ z y q1_cut p_star m : ℕ}
    {D₀ D_U ε₁ ε₂ err₁_U err₂_U err_U F_max : ℝ}
    (hEven : Even N) (hz₀2 : 2 ≤ z₀) (hz₀z : z₀ ≤ z) (hq1 : q1_cut ≤ p_star) (hp_star : 2 ≤ p_star)
    (hD₀ : 1 < D₀) (hD₀z : (z₀ : ℝ) ≤ D₀) (hDU_pos : 0 < D_U)
    (hDz : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_U / (q : ℝ))
    (hε1_0 : 0 < ε₁) (hε1 : ε₁ ≤ 1 / 74) (hε2_0 : 0 < ε₂) (hε2 : ε₂ ≤ 1 / 74)
    (hM1 : AllLevelsMertensCond gTot (largeBlockPrimes N z₀ p_star) (1 + ε₁))
    (hM2 : AllLevelsMertensCond gTot (largeBlockPrimes N z z₀) (1 + ε₂))
    (herr1U_nn : 0 ≤ err₁_U)
    (herr1U : (1 + bonfTailErr q1_cut p_star m) *
        (buchstabF cBuchstab (Real.log D₀ / Real.log (z₀ : ℝ)) +
          ε₁ * C1_bjs constDecaySeq ε₁ * Real.exp 2 * h_bjs (Real.log D₀ / Real.log (z₀ : ℝ))) ≤
        1 + err₁_U)
    (herr2U : ε₂ * C1_bjs constDecaySeq ε₂ ≤ err₂_U)
    (hF_max : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) ≤ F_max)
    (herr_U : err₁_U * F_max + (1 + err₁_U) * err₂_U ≤ err_U) :
    let D_U2 : ℕ → ℝ := fun q => D_U / (q : ℝ)
    let hD_U2 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 ≤ D_U2 q := fun q hq =>
      le_trans (by exact_mod_cast (by lia : 1 ≤ z)) (hDz q hq)
    let U := twoStageUpperSubSieveFamily N z₀ z y q1_cut p_star m hz₀z hq1 hEven hp_star D₀ hD₀ D_U2 hD_U2
    ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U) := by
  intro D_U2 hD_U2 U q hq
  set D₁p := bonfPreSievedUpperSingleDset N z₀ q1_cut p_star m D₀
  set P₂ := largeBlockPrimes N z z₀
  set D₂p := preSievedDset ∅ P₂ (DPlus (D_U2 q))
  have hA : ∀ d₁ ∈ D₁p, Squarefree d₁ ∧ 0 < d₁ ∧ ∀ p ∈ d₁.primeFactors, p < z₀ := fun d₁ hd₁ => by
    have hp := bonfPreSievedUpperSingle_props hEven hq1 hp_star hD₀ d₁ hd₁
    exact ⟨hp.1, hp.2.1.1,
      fun p hpf => hp.2.2.1 p (Nat.mem_primeFactors.mp hpf).1 (Nat.mem_primeFactors.mp hpf).2.1⟩
  have hP2_pr : ∀ p ∈ ∅ ∪ P₂, p.Prime := fun p hp => by
    simp only [Finset.empty_union] at hp; exact largeBlockPrimes_prime p hp
  have hB : ∀ d₂ ∈ D₂p, Squarefree d₂ ∧ 0 < d₂ ∧ ∀ p ∈ d₂.primeFactors, z₀ ≤ p := by
    intro d₂ hd₂
    have hsq := preSievedDset_squarefree hP2_pr (DPlus (D_U2 q)) d₂ hd₂
    rcases Finset.mem_image.mp hd₂ with ⟨⟨S, T⟩, hm2, rfl⟩
    have hS : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp (Finset.mem_product.mp hm2).1)
    have hT : T ⊆ P₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hm2).2).1
    subst hS; simp only [Finset.empty_union] at hsq ⊢
    refine ⟨hsq, Finset.prod_pos fun p hp => (largeBlockPrimes_prime p (hT hp)).pos, fun p hpf => ?_⟩
    have hpm := prime_dvd_prod_mem (Nat.mem_primeFactors.mp hpf).1
      (fun r hr => largeBlockPrimes_prime r (hT hr)) (Nat.mem_primeFactors.mp hpf).2.1
    exact (Finset.mem_filter.mp (hT hpm)).2
  have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
  have hq_ge_z : z ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
    linarith
  have hsum_eq :
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
        (1 / ((q : ℝ) - 1)) *
          ((∑ d₁ ∈ D₁p, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ)) *
            (∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ))) := by
    have hcop_q : ∀ d ∈ U.Dset q, Nat.Coprime q d := fun d hd => by
      refine hq_pr.coprime_iff_not_dvd.mpr fun hqd => ?_
      have hlt := U.Dset_smooth q hq d hd q hq_pr hqd
      lia
    have hsplit_q : (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) =
        (1 / ((q : ℝ) - 1)) * ∑ d ∈ U.Dset q, sqfreeMobiusLam d / (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Nat.totient_mul (hcop_q d hd), Nat.totient_prime hq_pr, Nat.cast_mul,
        Nat.cast_sub (by have := hq_pr.two_le; lia), Nat.cast_one]
      change sqfreeMobiusLam d / (((q : ℝ) - 1) * (Nat.totient d : ℝ)) = _
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul]
      ring
    rw [hsplit_q]
    congr 1
    change (∑ d ∈ (D₁p ×ˢ D₂p).image (fun x => x.1 * x.2), sqfreeMobiusLam d / (Nat.totient d : ℝ)) = _
    rw [Finset.sum_image (mul_injOn_split hA hB), Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    obtain ⟨_, h1pos, h1f⟩ := hA d₁ hd₁
    obtain ⟨_, h2pos, h2f⟩ := hB d₂ hd₂
    have hcop := coprime_of_pos_primeFactors_lt_ge h1pos h2pos h1f h2f
    rw [sqfreeMobiusLam_mul_of_coprime h1pos h2pos hcop, Nat.totient_mul hcop, Nat.cast_mul]
    ring
  rw [hsum_eq, VN_eq_VN_mul_sieveV_large hz₀z]
  have hVN0_nn : 0 ≤ BuchstabSwitching.External.VN N z₀ := by
    rw [← sieveV_gTot_sievePrimes_eq_VN]
    exact sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven hp).2
  have hVP2_nn : 0 ≤ sieveV gTot P₂ :=
    sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven (Finset.filter_subset _ _ hp)).2
  have hU1_bds := bonfPreSievedUpperSingle_totient_bounds (q1_cut := q1_cut) (p_star := p_star)
    (m := m) hEven hz₀2 hq1 hD₀z hε1_0 hε1 hM1
  have hW1_le : (∑ d₁ ∈ D₁p, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ)) ≤
      BuchstabSwitching.External.VN N z₀ * (1 + err₁_U) :=
    hU1_bds.2.trans (mul_le_mul_of_nonneg_left herr1U hVN0_nn)
  have hW1_nn : 0 ≤ ∑ d₁ ∈ D₁p, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ) :=
    hVN0_nn.trans hU1_bds.1
  have hP2_pos : ∀ p ∈ P₂, 1 ≤ p := fun p hp => (largeBlockPrimes_prime p hp).pos
  have hz2 : 2 ≤ z := le_trans hz₀2 hz₀z
  have hW2_eq : (∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ)) =
      sieveV gTot P₂ + ∑ k ∈ Finset.Icc 1 P₂.card, T_sum gTot (2 * k - 1) (D_U2 q) P₂ := by
    dsimp [D₂p]
    rw [preSieved_totient_sum_eq (Finset.disjoint_empty_left P₂) hP2_pr (DPlus (D_U2 q)),
      ri_main_term_upper_eq gTot (D_U2 q) P₂ hP2_pos]
    simp [sieveV]
  have hlog_eq : Real.log (D_U2 q) / Real.log (z : ℝ) =
      (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ) := by
    dsimp [D_U2]; rw [Real.log_div hDU_pos.ne' hq_pos.ne']
  set sq := (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)
  have hh_le_one : Real.exp 2 * h_bjs sq ≤ 1 := by
    have hle_exp : h_bjs sq ≤ Real.exp (-2) := by
      by_cases h2 : sq ≤ 2
      · rw [h_bjs_of_le_two h2]
      · push Not at h2
        by_cases h3 : sq ≤ 3
        · rw [h_bjs_of_two_to_three h2.le h3]; exact Real.exp_le_exp.mpr (by linarith)
        · push Not at h3
          rw [h_bjs_of_three_le h3.le]
          have h3s : 3 / sq ≤ 1 := (div_le_one (by linarith)).mpr h3.le
          have hex : Real.exp (-sq) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
          exact (mul_le_mul h3s hex (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left hle_exp (Real.exp_pos 2).le).trans_eq
      (by rw [← Real.exp_add]; norm_num)
  have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε₂ := tsum_nonneg fun k =>
    tauBJS_nonneg hε2_0.le (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
  have hW2_le : (∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ)) ≤
      sieveV gTot P₂ * (buchstabF cBuchstab sq + err₂_U) := by
    rw [hW2_eq]
    have hb := bjs_T_sum_odd_ub_tp hEven hz2 (hDz q hq) hε2_0 hε2 validDecaySeq_const hM2
    rw [hlog_eq] at hb
    have hE_le : ε₂ * C1_bjs constDecaySeq ε₂ * Real.exp 2 * h_bjs sq ≤ err₂_U := by
      have h1 : (ε₂ * C1_bjs constDecaySeq ε₂) * (Real.exp 2 * h_bjs sq) ≤
          (ε₂ * C1_bjs constDecaySeq ε₂) * 1 :=
        mul_le_mul_of_nonneg_left hh_le_one (mul_nonneg hε2_0.le hC1_nn)
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hVP2_nn)
  have hW2_nn : 0 ≤ ∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ) := by
    rw [hW2_eq]
    refine add_nonneg hVP2_nn (Finset.sum_nonneg fun k _ => ?_)
    unfold T_sum
    refine Finset.sum_nonneg fun S hS => ?_
    have hSP : S ⊆ P₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    split_ifs
    · refine mul_nonneg (Finset.prod_nonneg fun p hp => (gTot_mem_unit_of_even hEven
        (Finset.filter_subset _ _ (hSP hp))).1)
        (sieveV_nonneg fun p hp => (gTot_mem_unit_of_even hEven
          (Finset.filter_subset _ _ (Finset.filter_subset _ _ hp))).2)
    · exact le_rfl
  have hprod_le :
      (∑ d₁ ∈ D₁p, sqfreeMobiusLam d₁ / (Nat.totient d₁ : ℝ)) *
          (∑ d₂ ∈ D₂p, sqfreeMobiusLam d₂ / (Nat.totient d₂ : ℝ)) ≤
        (BuchstabSwitching.External.VN N z₀ * sieveV gTot P₂) * (buchstabF cBuchstab sq + err_U) := by
    have h1 := mul_le_mul hW1_le hW2_le hW2_nn (mul_nonneg hVN0_nn (by linarith))
    have hfac : (1 + err₁_U) * (buchstabF cBuchstab sq + err₂_U) ≤ buchstabF cBuchstab sq + err_U := by
      have hF := mul_le_mul_of_nonneg_left (hF_max q hq) herr1U_nn
      linarith
    have h2 : (BuchstabSwitching.External.VN N z₀ * (1 + err₁_U)) *
          (sieveV gTot P₂ * (buchstabF cBuchstab sq + err₂_U)) =
        (BuchstabSwitching.External.VN N z₀ * sieveV gTot P₂) *
          ((1 + err₁_U) * (buchstabF cBuchstab sq + err₂_U)) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hfac (mul_nonneg hVN0_nn hVP2_nn))
  have hmul := mul_le_mul_of_nonneg_left hprod_le (one_div_nonneg.mpr hq_sub_pos.le)
  refine hmul.trans_eq ?_; ring

end TwoStageBilinearSieve

/-! ### Section 4: Certified 128-Panel Stieltjes Bound (`θ_U = 4830/10000`, `β = 90910/1000000`) -/

section Certified128Panel

/-- 3-tier 128-panel rational partition of `[1/11, 1/3]`:
16 panels on `[3/33, 7/33]`, 40 panels on `[7/33, 9/33]`, 72 panels on `[9/33, 11/33]`. -/
def panels128Beta11 (i : Fin 129) : ℚ :=
  if i.val < 16 then (3 : ℚ) / 33 + (i.val : ℚ) / 132
  else if i.val < 56 then (7 : ℚ) / 33 + ((i.val - 16 : ℕ) : ℚ) / 660
  else (9 : ℚ) / 33 + ((i.val - 56 : ℕ) : ℚ) / 1188

theorem panels128Beta11_zero : panels128Beta11 0 = 1 / 11 := by decide +kernel
theorem panels128Beta11_last : panels128Beta11 (Fin.last 128) = 1 / 3 := by decide +kernel
theorem panels128Beta11_mono : Monotone panels128Beta11 := by decide +kernel

/-- Kernel-certified 128-panel rational upper bounds at `θ_U = 4830 / 10000`,
`β = 90910 / 1000000` (giving `main ≤ 8006 / 10000`, `logSum ≤ 6500 / 10000`, `FSum ≤ 10130 / 100`). -/
theorem cert_128panel_1_11_4830 :
    panelMainSumQ panels128Beta11 (4830 / 10000) (90910 / 1000000) 4 ≤ 8006 / 10000 ∧
      panelLogSumQ panels128Beta11 ≤ 6500 / 10000 ∧
      panelFSumQ panels128Beta11 (4830 / 10000) (90910 / 1000000) 4 ≤ 10130 / 100 := by
  decide +kernel

/-- **Certified 128-Panel Stieltjes Upper Bound (`t 0 = 1/11`, `β = 90910/1000000`, `θ_U = 4830/10000`)**:
Because `β = 90910 / 1000000 > 1 / 11`, both `hz_lo : Nat.ceil (N^(1/11)) ≤ z` and
`hz_hi : log z ≤ β * log N` hold simultaneously for `z = Nat.ceil (N^(1/11))` at all large `N`. -/
theorem stieltjes_128panel_1_11_4830_ub {N z y : ℕ} {D_U err δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_nn : 0 ≤ err) (hδ_nn : 0 ≤ δ_rec)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((90910 / 1000000 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4830 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels128Beta11 i : ℝ)) δ_rec) :
    (1 / 2 : ℝ) *
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          (1 / ((q : ℝ) - 1)) *
            (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err) ≤
      (8006 / 10000 : ℝ) + (6500 / 10000 : ℝ) * err + (10130 / 100 : ℝ) * δ_rec +
        64 * (err * δ_rec) := by
  have hs_bd : ∀ k : Fin 128,
      0 < ((4830 / 10000 : ℚ) - panels128Beta11 k.succ) / (90910 / 1000000) ∧
        ((4830 / 10000 : ℚ) - panels128Beta11 k.succ) / (90910 / 1000000) ≤ 5 := by decide +kernel
  have hbase := stieltjes_midPrimes_power_grid_ub (y := y) panels128Beta11 (4830 / 10000)
    (90910 / 1000000) 4 (by lia) hN1 hz2 herr_nn
    (by rw [panels128Beta11_zero]; norm_num) panels128Beta11_mono (by norm_num) hs_bd
    (by rw [panels128Beta11_zero]; exact hz_lo) hz_hi
    (by rw [panels128Beta11_last]; exact hy_hi) hDU_lo hrec
  obtain ⟨hc1, hc2, hc3⟩ := cert_128panel_1_11_4830
  have hc1' : (panelMainSumQ panels128Beta11 (4830 / 10000) (90910 / 1000000) 4 : ℝ) ≤ 8006 / 10000 := by
    have h := Rat.cast_le (K := ℝ).mpr hc1; push_cast at h; exact h
  have hc2' : (panelLogSumQ panels128Beta11 : ℝ) ≤ 6500 / 10000 := by
    have h := Rat.cast_le (K := ℝ).mpr hc2; push_cast at h; exact h
  have hc3' : (panelFSumQ panels128Beta11 (4830 / 10000) (90910 / 1000000) 4 : ℝ) ≤ 10130 / 100 := by
    have h := Rat.cast_le (K := ℝ).mpr hc3; push_cast at h; exact h
  have h1 : err * (panelLogSumQ panels128Beta11 : ℝ) ≤ (6500 / 10000 : ℝ) * err := by nlinarith
  have h2 : δ_rec * (panelFSumQ panels128Beta11 (4830 / 10000) (90910 / 1000000) 4 : ℝ) ≤
      (10130 / 100 : ℝ) * δ_rec := by nlinarith
  have h128 : ((128 : ℕ) : ℝ) / 2 = 64 := by norm_num
  rw [h128] at hbase
  linarith

/-- **Certified Combined `L - (1/2) U` Numerical Lower Bound (128 panels, `θ_U = 4830/10000`, `s_A ≥ 5.30`)**:
yields main-term coefficient
`≥ 1980 / 10000 - err_L - (6500/10000)*err_U - (10130/100)*δ_rec - 64*err_U*δ_rec`. -/
theorem combined_main_128panel_1_11_4830_lower {N z y : ℕ}
    (L : BuchstabSwitchingK2.External.LowerSieveSpec N z)
    (U : BuchstabSwitchingK2.External.UpperSubSieveFamily N z y)
    {D_U s_A err_L err_U δ_rec : ℝ}
    (hN1 : 1 < (N : ℝ)) (hz2 : 2 ≤ z)
    (herr_U_nn : 0 ≤ err_U) (hδ_nn : 0 ≤ δ_rec)
    (hsA : (530 / 100 : ℝ) ≤ s_A)
    (hz_lo : Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) ≤ z)
    (hz_hi : Real.log (z : ℝ) ≤ ((90910 / 1000000 : ℚ) : ℝ) * Real.log (N : ℝ))
    (hy_hi : y ≤ Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)))
    (hDU_lo : ((4830 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U)
    (hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z)
    (hL : BuchstabSwitching.External.VN N z * (buchstabf cBuchstab s_A - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ))
    (hU : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + err_U))
    (hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels128Beta11 i : ℝ)) δ_rec) :
    BuchstabSwitching.External.VN N z *
        ((1980 / 10000 : ℝ) - err_L - (6500 / 10000 : ℝ) * err_U -
          (10130 / 100 : ℝ) * δ_rec - 64 * (err_U * δ_rec)) ≤
      (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) -
        ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
          ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ) := by
  have hf_lb : (9986 / 10000 : ℝ) ≤ buchstabf cBuchstab s_A :=
    buchstabf_cBuchstab_ge_of_ge_530 hsA
  have hL' : BuchstabSwitching.External.VN N z * ((9986 / 10000 : ℝ) - err_L) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hVN_nn) hL
  have hSt := stieltjes_128panel_1_11_4830_ub hN1 hz2 herr_U_nn hδ_nn
    hz_lo hz_hi hy_hi hDU_lo hrec
  have hcomb := combined_L_sub_half_U_lower L U hVN_nn hL' hU hSt
  refine le_trans ?_ hcomb
  refine mul_le_mul_of_nonneg_left ?_ hVN_nn
  linarith

end Certified128Panel

/-! ### Section 5: Asymptotic Tail Ray Certificate (`X_tail = 10 ^ 25000`) & Main Assembly -/

section TailRayAssembly

private theorem four_e18_le_pow10_tp {k : ℕ} (hk : 19 ≤ k) : 4 * 10 ^ 18 ≤ 10 ^ k := by
  calc 4 * 10 ^ 18 ≤ 10 * 10 ^ 18 := Nat.mul_le_mul_right _ (by decide)
    _ = 10 ^ 19 := by decide
    _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk

private lemma rayCert_valid_of_pow10_tp {k : ℕ} (hk : 19 ≤ k) {m e n d : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hle : n + e ≤ m) :
    RayCert.valid { X_LS := 10 ^ k, main_num := m, err_num := e, net_num := n, den := d } = true := by
  have h1 : 4 * 10 ^ 18 ≤ 10 ^ k := four_e18_le_pow10_tp hk
  rw [RayCert.valid, decide_eq_true h1, decide_eq_true hd, decide_eq_true hn, decide_eq_true hle]
  rfl

private lemma rayCert_X_LS_of_pow10_tp {k m e n d : ℕ} :
    ({ X_LS := 10 ^ k, main_num := m, err_num := e, net_num := n, den := d } : RayCert).X_LS =
      10 ^ k := rfl

/-- Certified asymptotic pure-GRH tail ray at `X_LS = 10 ^ 25000` (`net_lb = 1 / 100`). -/
def pureGRHTailRayCert : RayCert where
  X_LS := 10 ^ 25000
  main_num := 35000
  err_num := 25000
  net_num := 10000
  den := 1000000

theorem pureGRHTailRayCert_valid : pureGRHTailRayCert.valid = true :=
  rayCert_valid_of_pow10_tp (k := 25000) (by decide) (by decide) (by decide) (by decide)

private lemma rpow10_le_of_pow10_le {k N : ℕ} (h : 10 ^ k ≤ N) :
    (10 : ℝ) ^ (k : ℝ) ≤ (N : ℝ) := by
  rw [Real.rpow_natCast]
  have h' := Nat.cast_le (α := ℝ).mpr h
  rw [Nat.cast_pow, Nat.cast_ofNat] at h'
  exact h'

private lemma pow10_le_of_rpow10_le {k z : ℕ} (h : (10 : ℝ) ^ (k : ℝ) ≤ (z : ℝ)) :
    10 ^ k ≤ z := by
  rw [Real.rpow_natCast] at h
  have h' : ((10 ^ k : ℕ) : ℝ) ≤ (z : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact h
  exact Nat.cast_le.mp h'

private lemma log_N_ge_57564 {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    (57564 : ℝ) ≤ Real.log (N : ℝ) := by
  have hN' : (10 : ℝ) ^ (25000 : ℝ) ≤ (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using rpow10_le_of_pow10_le hN
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hN'
  rw [Real.log_rpow (by norm_num)] at hlog
  linarith [log_ten_ge]

private lemma log10_le_logN_div_25000 {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    Real.log (10 : ℝ) ≤ Real.log (N : ℝ) / 25000 := by
  have hN' : (10 : ℝ) ^ (25000 : ℝ) ≤ (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using rpow10_le_of_pow10_le hN
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hN'
  rw [Real.log_rpow (by norm_num)] at hlog
  linarith

private lemma ten_pow5_log_sq_le_rpow {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    (10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by decide)) hN
    exact_mod_cast this
  have hlogN : (57564 : ℝ) ≤ Real.log (N : ℝ) := log_N_ge_57564 hN
  set t : ℝ := Real.log (N : ℝ) / 10000
  have ht : (575 / 100 : ℝ) ≤ t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := by linarith
  have hexp_t : t ^ 3 / 6 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have h1 : 0 ≤ 1 + t + t ^ 2 / 2 := by positivity
    linarith
  have hrpow : (N : ℝ) ^ (1 / 1000 : ℝ) = (Real.exp t) ^ (10 : ℕ) := by
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_nat_mul]
    congr 1; dsimp [t]; ring
  rw [hrpow]
  have hpow10 : (t ^ 3 / 6) ^ (10 : ℕ) ≤ (Real.exp t) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hexp_t 10
  have ht28 : (10 : ℝ) ^ (13 : ℕ) * 6 ^ (10 : ℕ) ≤ t ^ (28 : ℕ) := by
    calc (10 : ℝ) ^ (13 : ℕ) * 6 ^ (10 : ℕ) ≤ (575 / 100 : ℝ) ^ (28 : ℕ) := by norm_num
      _ ≤ t ^ (28 : ℕ) := pow_le_pow_left₀ (by norm_num) ht 28
  have hlog_eq : Real.log (N : ℝ) = 10000 * t := by dsimp [t]; ring
  rw [hlog_eq]
  have hstep : (10 : ℝ) ^ (5 : ℕ) * (10000 * t) ^ 2 ≤ (t ^ 3 / 6) ^ (10 : ℕ) := by
    rw [div_pow, ← pow_mul]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 ^ (10 : ℕ))]
    have hpow30 : t ^ (3 * 10) = t ^ 2 * t ^ (28 : ℕ) := by rw [← pow_add]
    rw [hpow30]
    have hmul := mul_le_mul_of_nonneg_left ht28 (sq_nonneg t)
    linarith
  exact hstep.trans hpow10

private lemma rpow_one_eleventh_ge {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    (10 : ℝ) ^ (2000 : ℝ) ≤ (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) := by
  have hN' : (10 : ℝ) ^ (25000 : ℝ) ≤ (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using rpow10_le_of_pow10_le hN
  have h1 : (10 : ℝ) ^ (22000 : ℝ) ≤ (N : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) hN'
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1
    (by norm_num : (0 : ℝ) ≤ ((1 / 11 : ℚ) : ℝ))
  have h3 : ((10 : ℝ) ^ (22000 : ℝ)) ^ ((1 / 11 : ℚ) : ℝ) = (10 : ℝ) ^ (2000 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; push_cast; norm_num
  rwa [h3] at h2

private lemma rec_panel_bound_of_ge {N : ℕ} (hN : 10 ^ 25000 ≤ N)
    (hPrimePred1 : ∀ {w z₁ : ℝ}, (10 : ℝ) ^ (20 : ℕ) ≤ w → w ≤ z₁ →
      |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
          Real.log (Real.log z₁ / Real.log w)| ≤
        451 / (w ^ (1 / 4 : ℝ) * Real.log w)) :
    PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels128Beta11 i : ℝ)) (1 / 10 ^ 10) := by
  have hN_ge2 : 2 ≤ N :=
    le_trans (le_trans (by decide : 2 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))) hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 1 < N)
  have hx_mono : Monotone (fun i : Fin 129 => (N : ℝ) ^ (panels128Beta11 i : ℝ)) := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le hN1.le (by exact_mod_cast panels128Beta11_mono hij)
  have hx0_2000 : (10 : ℝ) ^ (2000 : ℝ) ≤ (N : ℝ) ^ (panels128Beta11 0 : ℝ) := by
    rw [panels128Beta11_zero]; exact rpow_one_eleventh_ge hN
  have h20_le : (10 : ℝ) ^ (20 : ℕ) ≤ (10 : ℝ) ^ (2000 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine primeRecipPredPanelBound_of_pred1 hPrimePred1 hx_mono (h20_le.trans hx0_2000) ?_
  have hqtr : (10 : ℝ) ^ (500 : ℝ) ≤ ((N : ℝ) ^ (panels128Beta11 0 : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hx0_2000
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((10 : ℝ) ^ (2000 : ℝ)) ^ (1 / 4 : ℝ) = (10 : ℝ) ^ (500 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; norm_num
    rwa [h2] at h1
  have hlog0 : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (panels128Beta11 0 : ℝ)) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hx0_2000
    rw [Real.log_rpow (by norm_num)] at h1
    linarith [log_ten_ge]
  have hden : (10 : ℝ) ^ (500 : ℝ) * 1 ≤
      ((N : ℝ) ^ (panels128Beta11 0 : ℝ)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (panels128Beta11 0 : ℝ)) :=
    mul_le_mul hqtr hlog0 (by norm_num) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
  have h500 : (451 : ℝ) * (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (500 : ℝ) * 1 := by
    calc (451 : ℝ) * (10 : ℝ) ^ (10 : ℕ) ≤ (10 : ℝ) ^ (3 : ℕ) * (10 : ℝ) ^ (10 : ℕ) := by norm_num
      _ = (10 : ℝ) ^ (13 : ℝ) := by rw [← pow_add, ← Real.rpow_natCast]; norm_num
      _ ≤ (10 : ℝ) ^ (500 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (10 : ℝ) ^ (500 : ℝ) * 1 := (mul_one _).symm
  have h500_pos : (0 : ℝ) < (10 : ℝ) ^ (500 : ℝ) * 1 :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) one_pos
  have hrat : (451 : ℝ) / ((10 : ℝ) ^ (500 : ℝ) * 1) ≤ 1 / (10 : ℝ) ^ (10 : ℕ) := by
    rw [div_le_div_iff₀ h500_pos (pow_pos (by norm_num) 10), one_mul]
    exact h500
  exact (div_le_div_of_nonneg_left (by norm_num) h500_pos hden).trans hrat

private lemma logz_ub_of_ge {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    let z : ℕ := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
    Real.log (z : ℝ) ≤ ((90910 / 1000000 : ℚ) : ℝ) * Real.log (N : ℝ) := by
  intro z
  have hN_ge2 : 2 ≤ N :=
    le_trans (le_trans (by decide : 2 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hlogN_ge : (57564 : ℝ) ≤ Real.log (N : ℝ) := log_N_ge_57564 hN
  have hz_rpow : (10 : ℝ) ^ (2000 : ℝ) ≤ (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) := rpow_one_eleventh_ge hN
  have h10p : (0 : ℝ) < (10 : ℝ) ^ (2000 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrp_pos : (0 : ℝ) < (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) := lt_of_lt_of_le h10p hz_rpow
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le hrp_pos (Nat.le_ceil _)
  have hz_lt : (z : ℝ) < (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) + 1 := Nat.ceil_lt_add_one hrp_pos.le
  have hinv : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) / (10 : ℝ) ^ (2000 : ℝ) :=
    (one_le_div h10p).mpr hz_rpow
  have h1 : (z : ℝ) ≤ (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) * (1 + 1 / (10 : ℝ) ^ (2000 : ℝ)) := by
    have hmul : (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) * (1 + 1 / (10 : ℝ) ^ (2000 : ℝ)) =
        (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) + (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) / (10 : ℝ) ^ (2000 : ℝ) := by ring
    linarith
  have h1add_pos : (0 : ℝ) < 1 + 1 / (10 : ℝ) ^ (2000 : ℝ) := add_pos one_pos (one_div_pos.mpr h10p)
  have hlog1 : Real.log (z : ℝ) ≤
      Real.log ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ)) + Real.log (1 + 1 / (10 : ℝ) ^ (2000 : ℝ)) := by
    rw [← Real.log_mul hrp_pos.ne' h1add_pos.ne']
    exact Real.log_le_log hz_pos h1
  rw [Real.log_rpow hNpos] at hlog1
  have hlog_add : Real.log (1 + 1 / (10 : ℝ) ^ (2000 : ℝ)) ≤ 1 / (10 : ℝ) ^ (2000 : ℝ) := by
    have := Real.log_le_sub_one_of_pos h1add_pos; linarith
  have htiny : (1 : ℝ) / (10 : ℝ) ^ (2000 : ℝ) ≤ 1 / 1000 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      _ ≤ (10 : ℝ) ^ (2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  push_cast at hlog1 ⊢
  linarith

private lemma tail_basic_bounds_of_ge {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    let z : ℕ := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
    (10 : ℝ) ^ (40 : ℕ) ≤ (N : ℝ) ∧ 2 ≤ N ∧ 2000 ≤ z ∧ 10 ^ 28 ≤ z := by
  intro z
  have hN40 : (10 : ℝ) ^ (40 : ℕ) ≤ (N : ℝ) := by
    have h40 : (10 : ℝ) ^ (40 : ℕ) ≤ (10 : ℝ) ^ (25000 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h40.trans (by simpa only [Nat.cast_ofNat] using rpow10_le_of_pow10_le hN)
  have hN2 : 2 ≤ N :=
    le_trans (le_trans (by decide : 2 ≤ 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))) hN
  have hz_ge : 10 ^ 2000 ≤ z :=
    pow10_le_of_rpow10_le (by simpa only [Nat.cast_ofNat] using (rpow_one_eleventh_ge hN).trans (Nat.le_ceil _))
  have hz2000 : 2000 ≤ z :=
    le_trans (le_trans (by decide : 2000 ≤ 10 ^ 4) (Nat.pow_le_pow_right (by decide) (by decide))) hz_ge
  have hz28 : 10 ^ 28 ≤ z := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hz_ge
  exact ⟨hN40, hN2, hz2000, hz28⟩

private lemma pureGRHTailRayCert_diff :
    (pureGRHTailRayCert.main_lb - pureGRHTailRayCert.err_ub : ℝ) = 1 / 100 := by
  unfold pureGRHTailRayCert RayCert.main_lb RayCert.err_ub
  push_cast; norm_num

private lemma twoStage_calibrated_totient_bounds {N z₀ z y : ℕ} {D₀ D_L2 D_U : ℝ}
    (hEven : Even N) (hz₀2 : 2 ≤ z₀) (hz₀z : z₀ ≤ z)
    (hD₀_gt1 : 1 < D₀) (hD₀_z1 : (z₀ : ℝ) ≤ D₀) (hD₀_z2 : (z₀ : ℝ) ^ 2 ≤ D₀)
    (hs₀_eq : Real.log D₀ / Real.log (z₀ : ℝ) = 13)
    (hDL2_gt1 : 1 < D_L2) (hDL2_z2 : (z : ℝ) ^ 2 ≤ D_L2)
    (hsA_ge : (530 / 100 : ℝ) ≤ Real.log D_L2 / Real.log (z : ℝ))
    (hDU_pos : 0 < D_U)
    (hDz_U : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_U / (q : ℝ))
    (hD_U2_gt1 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_U / (q : ℝ))
    (hq_sq_ge : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (164 / 100 : ℝ) ≤ (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ))
    (hM1 : AllLevelsMertensCond gTot (largeBlockPrimes N z₀ 1009) (1 + 1 / 75))
    (hM2 : AllLevelsMertensCond gTot (largeBlockPrimes N z z₀) (1 + 71 / 100000000)) :
    let L := twoStageLowerSieveSpec N z₀ z 11 1009 3 hz₀z (by decide) hEven (by decide)
      D₀ D_L2 hD₀_gt1 hDL2_gt1.le
    let U := twoStageUpperSubSieveFamily N z₀ z y 11 1009 3 hz₀z (by decide) hEven (by decide)
      D₀ hD₀_gt1 (fun q => D_U / (q : ℝ)) (fun q hq => (hD_U2_gt1 q hq).le)
    (BuchstabSwitching.External.VN N z *
        (buchstabf cBuchstab (Real.log D_L2 / Real.log (z : ℝ)) - 375 / 100000) ≤
      ∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) ∧
    (∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
      (∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ)) ≤
        (BuchstabSwitching.External.VN N z / ((q : ℝ) - 1)) *
          (buchstabF cBuchstab ((Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ)) + 640 / 100000)) := by
  intro L U
  have hC12_75 := C1_C2_bjs_const_1_75_le
  have hC12_tiny := C1_C2_bjs_const_tiny_le (ε := 71 / 100000000) (by norm_num) (by norm_num)
  have hbf13 := buchstabF_and_f_enclosure_of_ge_13 (s := 13) le_rfl
  have hh13 := exp_two_mul_h_bjs_le_of_ge_13 (s := 13) le_rfl
  have hh13_nn : 0 ≤ Real.exp 2 * h_bjs 13 := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg 13)
  have hbonf := bonfTailErr_11_1009_3_le
  have hbonf_nn : 0 ≤ bonfTailErr 11 1009 3 := bonfTailErr_nonneg 11 1009 3
  have hC1_75_nn : 0 ≤ C1_bjs constDecaySeq (1 / 75) := tsum_nonneg fun k =>
    tauBJS_nonneg (by norm_num) (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
  have hC2_75_nn : 0 ≤ C2_bjs constDecaySeq (1 / 75) := tsum_nonneg fun k =>
    tauBJS_nonneg (by norm_num) (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
  have hC1_t_nn : 0 ≤ C1_bjs constDecaySeq (71 / 100000000) := tsum_nonneg fun k =>
    tauBJS_nonneg (by norm_num) (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
  have hC2_t_nn : 0 ≤ C2_bjs constDecaySeq (71 / 100000000) := tsum_nonneg fun k =>
    tauBJS_nonneg (by norm_num) (fun j hj => (validDecaySeq_const.1 j hj).1.le) _
  have hE1_C1 : (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 ≤ 74 / 100000 := by
    have h1 : (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * (Real.exp 2 * h_bjs 13) ≤
        (1 / 75 : ℝ) * 14100 * (39 / 10000000) :=
      mul_le_mul (by linarith [hC12_75.1]) hh13 hh13_nn (by norm_num)
    linarith
  have hE1_C2 : (1 / 75 : ℝ) * C2_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 ≤ 74 / 100000 := by
    have h1 : (1 / 75 : ℝ) * C2_bjs constDecaySeq (1 / 75) * (Real.exp 2 * h_bjs 13) ≤
        (1 / 75 : ℝ) * 14100 * (39 / 10000000) :=
      mul_le_mul (by linarith [hC12_75.2]) hh13 hh13_nn (by norm_num)
    linarith
  have hE1_C1_nn : 0 ≤ (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 := by
    have := h_bjs_nonneg 13; positivity
  have hF13_pos : 0 ≤ buchstabF cBuchstab 13 + (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 := by
    have := buchstabF_pos cBuchstab_pos (by norm_num : (0 : ℝ) < 13); linarith
  have herr1L_bd :
      (1 - buchstabf cBuchstab 13) +
        (1 / 75 : ℝ) * C2_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 +
        bonfTailErr 11 1009 3 *
          (buchstabF cBuchstab 13 +
            (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13) ≤ 172 / 100000 := by
    have hmul : bonfTailErr 11 1009 3 *
        (buchstabF cBuchstab 13 + (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13) ≤
        (86 / 100000 : ℝ) * (1 + 11 / 100000 + 74 / 100000) :=
      mul_le_mul hbonf (by linarith [hbf13.1, hE1_C1]) hF13_pos (by norm_num)
    linarith [hbf13.2, hE1_C2]
  have herr1U_bd :
      (1 + bonfTailErr 11 1009 3) *
        (buchstabF cBuchstab 13 +
          (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13) ≤ 1 + 172 / 100000 := by
    have hmul := mul_le_mul (show 1 + bonfTailErr 11 1009 3 ≤ 1 + 86 / 100000 by linarith)
      (show buchstabF cBuchstab 13 + (1 / 75 : ℝ) * C1_bjs constDecaySeq (1 / 75) * Real.exp 2 * h_bjs 13 ≤
        1 + 11 / 100000 + 74 / 100000 by linarith [hbf13.1, hE1_C1]) hF13_pos (by norm_num)
    exact hmul.trans (by norm_num)
  have hh_sA := exp_two_mul_h_bjs_le_of_ge_530 hsA_ge
  have hh_sA_nn : 0 ≤ Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ)) :=
    mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg _)
  have hE2_L : (71 / 100000000 : ℝ) * C2_bjs constDecaySeq (71 / 100000000) *
      Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ)) ≤ 27 / 100000 := by
    have h1 : (71 / 100000000 : ℝ) * C2_bjs constDecaySeq (71 / 100000000) *
        (Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ))) ≤
        (71 / 100000000 : ℝ) * 3680 * (1 / 10) :=
      mul_le_mul (by linarith [hC12_tiny.2]) hh_sA hh_sA_nn (by norm_num)
    linarith
  have hE2_U_sA : (71 / 100000000 : ℝ) * C1_bjs constDecaySeq (71 / 100000000) *
      Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ)) ≤ 27 / 100000 := by
    have h1 : (71 / 100000000 : ℝ) * C1_bjs constDecaySeq (71 / 100000000) *
        (Real.exp 2 * h_bjs (Real.log D_L2 / Real.log (z : ℝ))) ≤
        (71 / 100000000 : ℝ) * 3680 * (1 / 10) :=
      mul_le_mul (by linarith [hC12_tiny.1]) hh_sA hh_sA_nn (by norm_num)
    linarith
  have hE2_U_all : (71 / 100000000 : ℝ) * C1_bjs constDecaySeq (71 / 100000000) ≤ 262 / 100000 := by
    linarith [hC12_tiny.1]
  constructor
  · have hf530 := buchstabf_cBuchstab_ge_of_ge_530 hsA_ge
    have hbase := twoStageLower_totient_sum_ge_bjs (z := z) (q1_cut := 11) (p_star := 1009) (m := 3)
      (err₁_L := 172 / 100000) (err₁_U := 172 / 100000) (err₂_L := 27 / 100000) (err₂_U := 27 / 100000)
      hEven hz₀2 hz₀z (by decide) (by decide) hD₀_z2 hDL2_z2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hM2
      (by rw [hs₀_eq]; linarith [hbf13.2, hE1_C2])
      (by rw [hs₀_eq]; exact herr1L_bd)
      (by rw [hs₀_eq]; linarith [herr1U_bd])
      hE2_L hE2_U_sA (by norm_num) (by linarith)
    have hF_sA_le : buchstabF cBuchstab (Real.log D_L2 / Real.log (z : ℝ)) ≤ 101 / 100 := by
      have hanti := buchstabF_antitoneOn cBuchstab_pos
        (by simp only [Set.mem_Ioi]; norm_num : (5 : ℝ) ∈ Set.Ioi 0)
        (by simp only [Set.mem_Ioi]; linarith)
        (by linarith : (5 : ℝ) ≤ Real.log D_L2 / Real.log (z : ℝ))
      exact hanti.trans buchstabF_cBuchstab_five_le
    have hVN_nn : 0 ≤ BuchstabSwitching.External.VN N z :=
      (BuchstabSwitching.External.VN_pos_of_even z hEven).le
    refine le_trans ?_ hbase
    refine mul_le_mul_of_nonneg_left ?_ hVN_nn
    linarith
  · exact twoStageUpper_totient_sum_le_bjs_additive (z := z) (y := y) (q1_cut := 11) (p_star := 1009)
      (m := 3) (err₁_U := 172 / 100000) (err₂_U := 262 / 100000) (err_U := 640 / 100000)
      (F_max := 218 / 100) hEven hz₀2 hz₀z (by decide) (by decide)
      hD₀_gt1 hD₀_z1 hDU_pos hDz_U
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM1 hM2
      (by norm_num) (by rw [hs₀_eq]; exact herr1U_bd) hE2_U_all
      (fun q hq => buchstabF_cBuchstab_le_218_of_ge (hq_sq_ge q hq)) (by norm_num)

private lemma tail_explicit_remainders_le {N z : ℕ} {D_A : ℝ}
    (hDA_def : D_A = Real.sqrt (N : ℝ) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2))
    (hN1 : (1 : ℝ) < (N : ℝ)) (hlogN_ge : (57564 : ℝ) ≤ Real.log (N : ℝ))
    (hz2 : 2 ≤ z) (hz_ge_rpow : (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) ≤ (z : ℝ))
    (hden_le : (10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 1000 : ℝ))
    (hDA_pos : 0 < D_A) (hDA_sqrt : D_A ≤ Real.sqrt (N : ℝ)) :
    ((1 / 2 : ℝ) * ((47 / 10 : ℝ) * (N : ℝ) * Real.log (N : ℝ) / ((z : ℝ) - 1)) ≤
        (1 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) ∧
    ((41 / 100 : ℝ) * D_A * (47 / 10 : ℝ) * Real.log (N : ℝ) ≤
        (1 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) ∧
    ((41 / 100 : ℝ) * D_A * ((3 / 2 : ℝ) * Real.log D_A + 95) * Real.sqrt (N : ℝ) ≤
        (1 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hz_sub_pos : (0 : ℝ) < (z : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      linarith
    have hN_rpow_le : (N : ℝ) ^ (1 / 1000 : ℝ) ≤ (N : ℝ) ^ ((1 / 11 : ℚ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
    have hlog_sq_le : (10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2 ≤ (z : ℝ) :=
      hden_le.trans (hN_rpow_le.trans hz_ge_rpow)
    have hden_lb : (5000 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (z : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ hz_sub_pos]
    have hmul : (1 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * ((5000 : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        5 * (N : ℝ) * Real.log (N : ℝ) := by
      field_simp [hlogN_pos.ne']; ring
    have hle := mul_le_mul_of_nonneg_left hden_lb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) (div_nonneg hNpos.le hlogN_pos.le))
    have hNlog_nn : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := mul_nonneg hNpos.le hlogN_pos.le
    linarith
  · rw [hDA_def]
    have hsqrt_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
    have hsimp : (41 / 100 : ℝ) * (Real.sqrt (N : ℝ) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2)) *
        (47 / 10 : ℝ) * Real.log (N : ℝ) =
        ((41 / 100 : ℝ) * (47 / 10) / (10 : ℝ) ^ (5 : ℕ)) * (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) := by
      field_simp [hlogN_pos.ne']
    rw [hsimp]
    have h1 : Real.sqrt (N : ℝ) / Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hsqrt_le hlogN_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1
      (show (0 : ℝ) ≤ (41 / 100 : ℝ) * (47 / 10) / (10 : ℝ) ^ (5 : ℕ) by norm_num)
    exact h2.trans (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hNpos.le hlogN_pos.le))
  · have hlogDA_ub : Real.log D_A ≤ Real.log (N : ℝ) :=
      Real.log_le_log hDA_pos (hDA_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩))
    have hbr_le : (3 / 2 : ℝ) * Real.log D_A + 95 ≤ 2 * Real.log (N : ℝ) := by linarith
    have h1 : (41 / 100 : ℝ) * D_A * ((3 / 2 : ℝ) * Real.log D_A + 95) * Real.sqrt (N : ℝ) ≤
        (41 / 100 : ℝ) * D_A * (2 * Real.log (N : ℝ)) * Real.sqrt (N : ℝ) := by
      have hnn : 0 ≤ (41 / 100 : ℝ) * D_A * Real.sqrt (N : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hbr_le hnn
      linarith
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have h2 : (41 / 100 : ℝ) * D_A * (2 * Real.log (N : ℝ)) * Real.sqrt (N : ℝ) =
        ((82 / 100 : ℝ) / (10 : ℝ) ^ (5 : ℕ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [hDA_def]
      calc (41 / 100 : ℝ) * (Real.sqrt (N : ℝ) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2)) *
            (2 * Real.log (N : ℝ)) * Real.sqrt (N : ℝ)
          = ((82 / 100 : ℝ) / (10 : ℝ) ^ (5 : ℕ)) *
              ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
        _ = ((82 / 100 : ℝ) / (10 : ℝ) ^ (5 : ℕ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
              rw [hsq]; field_simp [hlogN_pos.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hNpos.le hlogN_pos.le))

/-- **Component-Parametric Pure-GRH Squarefree 1-Step Constant-Weight Sieve Bundle (`X_tail = 10 ^ 25000`)**:
Assembles `PureGRHSqfreeConstSieveLemmas SmoothExplicitFormula.bochnerKernel (1 / 50) (47 / 10) (10^40) (3 / 2) 95 pureGRHTailRayCert`
from the verbatim theorem signatures of `MertensAndEulerFromCesaro` (`hPrimePred1`, `hMertens151`,
`hVN_log`) and `SmoothedBSetDispersion` (`hB_side`). -/
theorem bochner_sqfree_const_sieveLemmas_of_components
    (hPrimePred1 : ∀ {w z₁ : ℝ}, (10 : ℝ) ^ (20 : ℕ) ≤ w → w ≤ z₁ →
      |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
          Real.log (Real.log z₁ / Real.log w)| ≤
        451 / (w ^ (1 / 4 : ℝ) * Real.log w))
    (hMertens151 : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 151 ≤ p) →
      BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 75))
    (hVN_log : ∀ {N y : ℕ}, Even N → 2000 ≤ y →
      (72 / 100 : ℝ) ≤ BuchstabSwitching.External.VN N y * Real.log (y : ℝ))
    (hB_side : ∀ N : ℕ, Even N → 10 ^ 25000 ≤ N →
      let z := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
      let y := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
      ∃ B_ub : ℝ,
        (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
          (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub ∧
        (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z) :
    PureGRH.PureGRHSqfreeConstSieveLemmas SmoothExplicitFormula.bochnerKernel
      (1 / 50) (47 / 10) ((10 : ℝ) ^ (40 : ℕ)) (3 / 2) 95 pureGRHTailRayCert where
  kernel := PureGRH.bochnerKernel_bounded
  kappa1_nn := by norm_num
  kappa0_nn := by norm_num
  ray_valid := pureGRHTailRayCert_valid
  ray_main := by
    intro _hSmoothEF _hDisp N hEven hN
    have hX : pureGRHTailRayCert.X_LS = 10 ^ 25000 := rayCert_X_LS_of_pow10_tp (k := 25000)
    rw [hX] at hN
    set z : ℕ := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
    set y : ℕ := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
    set z₀ : ℕ := 10 ^ 28
    set D₀ : ℝ := ((z₀ : ℝ)) ^ (13 : ℕ)
    set D_A : ℝ := Real.sqrt (N : ℝ) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2)
    set D_L2 : ℝ := D_A / (10 : ℝ) ^ (388 : ℝ)
    set D_U : ℝ := D_A / (10 : ℝ) ^ (385 : ℝ)
    obtain ⟨hN40, hN_ge_two, hz2000, hz₀z⟩ := tail_basic_bounds_of_ge hN
    have hlogN_ge : (57564 : ℝ) ≤ Real.log (N : ℝ) := log_N_ge_57564 hN
    have hlog10_le : Real.log (10 : ℝ) ≤ Real.log (N : ℝ) / 25000 := log10_le_logN_div_25000 hN
    have hlogz_ub : Real.log (z : ℝ) ≤ ((90910 / 1000000 : ℚ) : ℝ) * Real.log (N : ℝ) := logz_ub_of_ge hN
    have hden_le : (10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (1 / 1000 : ℝ) :=
      ten_pow5_log_sq_le_rpow hN
    have hrec : PrimeRecipPredPanelBound N (fun i => (N : ℝ) ^ (panels128Beta11 i : ℝ)) (1 / 10 ^ 10) :=
      rec_panel_bound_of_ge hN hPrimePred1
    rcases hB_side N hEven hN with ⟨B_ub, hB_le, hB_bound⟩
    clear hN hX
    change 2000 ≤ z at hz2000
    change z₀ ≤ z at hz₀z
    change (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
        BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
      (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub at hB_le
    change (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z at hB_bound
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 1 < N)
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [hlogN_ge]
    have hz2 : 2 ≤ z := le_trans (by decide : 2 ≤ 2000) hz2000
    have hz_gt1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
    have hz_pos : (0 : ℝ) < (z : ℝ) := lt_trans zero_lt_one hz_gt1
    have hzy : z ≤ y := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
    have hy3 : N ≤ y ^ 3 := by
      have h1 : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by
        have hcl : (N : ℝ) ^ ((1 / 3 : ℚ) : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
        have hp := pow_le_pow_left₀ (Real.rpow_nonneg hNpos.le _) hcl 3
        have heq : ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; push_cast; norm_num
        linarith
      exact_mod_cast h1
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt1
    have h10_388_pos : (0 : ℝ) < (10 : ℝ) ^ (388 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h10_385_pos : (0 : ℝ) < (10 : ℝ) ^ (385 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h10_364_nn : (0 : ℝ) ≤ (10 : ℝ) ^ (364 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hlogDA_lb : (499 / 1000 : ℝ) * Real.log (N : ℝ) ≤ Real.log D_A := by
      have hDA_ge : (N : ℝ) ^ (499 / 1000 : ℝ) ≤ D_A := by
        dsimp [D_A]
        rw [le_div_iff₀ (mul_pos (by norm_num) (pow_pos hlogN_pos 2))]
        have hmul : (N : ℝ) ^ (499 / 1000 : ℝ) * ((10 : ℝ) ^ (5 : ℕ) * (Real.log (N : ℝ)) ^ 2) ≤
            (N : ℝ) ^ (499 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left hden_le (Real.rpow_nonneg hNpos.le _)
        have hadd : (N : ℝ) ^ (499 / 1000 : ℝ) * (N : ℝ) ^ (1 / 1000 : ℝ) = Real.sqrt (N : ℝ) := by
          rw [← Real.rpow_add hNpos, Real.sqrt_eq_rpow]; congr 1; norm_num
        linarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hDA_ge
      rwa [Real.log_rpow hNpos] at hlog
    have hDA_pos : 0 < D_A :=
      div_pos (Real.sqrt_pos.mpr hNpos) (mul_pos (by norm_num) (pow_pos hlogN_pos 2))
    have hDA20 : (10 : ℝ) ^ (20 : ℕ) ≤ D_A := by
      have hlog20 : Real.log ((10 : ℝ) ^ (20 : ℕ)) ≤ Real.log D_A := by
        rw [Real.log_pow]
        have h10_ub : Real.log 10 ≤ 3 := by
          have h1 : (10 : ℝ) ≤ Real.exp 3 := by
            have := taylor7_le_exp (x := (3 : ℝ)) (by norm_num); linarith
          have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
        push_cast; linarith
      exact (Real.log_le_log_iff (pow_pos (by norm_num) 20) hDA_pos).mp hlog20
    have hDA_sqrt : D_A ≤ Real.sqrt (N : ℝ) := by
      dsimp [D_A]
      refine div_le_self (Real.sqrt_nonneg _) ?_
      have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith [hlogN_ge]
      have hsq : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hlog1
      linarith [show (10 : ℝ) ^ (5 : ℕ) = 100000 by norm_num]
    have hlogDL2_lb : (12087 / 25000 : ℝ) * Real.log (N : ℝ) ≤ Real.log D_L2 := by
      dsimp [D_L2]
      rw [Real.log_div hDA_pos.ne' h10_388_pos.ne', Real.log_rpow (by norm_num)]
      linarith
    have hlogDU_lb : ((4830 / 10000 : ℚ) : ℝ) * Real.log (N : ℝ) ≤ Real.log D_U := by
      dsimp [D_U]
      rw [Real.log_div hDA_pos.ne' h10_385_pos.ne', Real.log_rpow (by norm_num)]
      push_cast; linarith
    have hDU_pos : 0 < D_U := div_pos hDA_pos h10_385_pos
    have hDL2_pos : 0 < D_L2 := div_pos hDA_pos h10_388_pos
    have hsA_ge : (530 / 100 : ℝ) ≤ Real.log D_L2 / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      push_cast at hlogz_ub
      have h1 : (530 / 100 : ℝ) * Real.log (z : ℝ) ≤
          (530 / 100 : ℝ) * ((90910 / 1000000 : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogz_ub (by norm_num)
      linarith
    have hDL2_z2 : (z : ℝ) ^ 2 ≤ D_L2 := by
      have hlog : Real.log ((z : ℝ) ^ 2) ≤ Real.log D_L2 := by
        rw [Real.log_pow, Nat.cast_ofNat]
        have h1 : (2 : ℝ) * Real.log (z : ℝ) ≤ (530 / 100 : ℝ) * Real.log (z : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hlogz_pos.le
        have h2 := (le_div_iff₀ hlogz_pos).mp hsA_ge
        linarith
      exact (Real.log_le_log_iff (pow_pos hz_pos 2) hDL2_pos).mp hlog
    have hD₀_gt1 : 1 < D₀ := by
      dsimp [D₀, z₀]
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < ((10 ^ 28 : ℕ) : ℝ)) (by decide : 13 ≠ 0)
    have hD₀_z2 : (z₀ : ℝ) ^ 2 ≤ D₀ := by
      dsimp [D₀, z₀]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have hD₀_z1 : (z₀ : ℝ) ≤ D₀ := by
      dsimp [D₀, z₀]
      have h1 : ((10 ^ 28 : ℕ) : ℝ) ^ (1 : ℕ) ≤ ((10 ^ 28 : ℕ) : ℝ) ^ (13 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      simpa using h1
    have hs₀_eq : Real.log D₀ / Real.log (z₀ : ℝ) = 13 := by
      dsimp [D₀]
      rw [Real.log_pow, Nat.cast_ofNat]
      have hlogz0_ne : Real.log (z₀ : ℝ) ≠ 0 :=
        (Real.log_pos (by dsimp [z₀]; norm_num)).ne'
      field_simp [hlogz0_ne]
    -- `D_U / q ≥ z` and `s_q ≥ 164 / 100` for all `q ∈ midPrimes N z y`:
    have hq_sq_ge : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y,
        (164 / 100 : ℝ) ≤ (Real.log D_U - Real.log (q : ℝ)) / Real.log (z : ℝ) := by
      intro q hq
      have hqy : q < y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
      have hq_lt_rpow : (q : ℝ) < (N : ℝ) ^ ((1 / 3 : ℚ) : ℝ) := by
        by_contra hge; push Not at hge
        have : y ≤ q := Nat.ceil_le.mpr hge
        lia
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
      have hlogq : Real.log (q : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) * Real.log (N : ℝ) := by
        have h := Real.log_le_log hq_pos hq_lt_rpow.le
        rwa [Real.log_rpow hNpos] at h
      rw [le_div_iff₀ hlogz_pos]
      push_cast at hlogz_ub hlogDU_lb hlogq
      have h1 : (164 / 100 : ℝ) * Real.log (z : ℝ) ≤
          (164 / 100 : ℝ) * ((90910 / 1000000 : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogz_ub (by norm_num)
      linarith
    have hDz_U : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, (z : ℝ) ≤ D_U / (q : ℝ) := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
      have hsq := hq_sq_ge q hq
      have hlog : Real.log (z : ℝ) ≤ Real.log (D_U / (q : ℝ)) := by
        rw [Real.log_div hDU_pos.ne' hq_pos.ne']
        have h1 := (le_div_iff₀ hlogz_pos).mp hsq
        linarith
      exact (Real.log_le_log_iff hz_pos (div_pos hDU_pos hq_pos)).mp hlog
    have hD_U2_gt1 : ∀ q ∈ BuchstabSwitchingK2.midPrimes N z y, 1 < D_U / (q : ℝ) := fun q hq =>
      lt_of_lt_of_le hz_gt1 (hDz_U q hq)
    have hDL2_gt1 : 1 < D_L2 :=
      lt_of_lt_of_le (one_lt_pow₀ hz_gt1 (by decide : 2 ≠ 0)) hDL2_z2
    -- Construct the Two-Stage Sieve specifications `L` and `U`:
    let D_U2 : ℕ → ℝ := fun q => D_U / (q : ℝ)
    let L := twoStageLowerSieveSpec N z₀ z 11 1009 3 hz₀z (by decide) hEven (by decide)
      D₀ D_L2 hD₀_gt1 hDL2_gt1.le
    let U := twoStageUpperSubSieveFamily N z₀ z y 11 1009 3 hz₀z (by decide) hEven (by decide)
      D₀ hD₀_gt1 D_U2 (fun q hq => (hD_U2_gt1 q hq).le)
    -- Squarefree & support bounds for `L` and `U`:
    have hD0_eq : D₀ = (10 : ℝ) ^ (364 : ℝ) := by
      have hz0_eq : (z₀ : ℝ) = (10 : ℝ) ^ (28 : ℝ) := by
        rw [show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        dsimp [z₀]; norm_num
      dsimp [D₀]
      rw [hz0_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; norm_num
    have hcapL_le : (bonfDivisorCap 11 1009 (2 * 3 + 1) : ℝ) * D₀ ≤ (10 : ℝ) ^ (388 : ℝ) := by
      have hc7 : (bonfDivisorCap 11 1009 7 : ℝ) ≤ (10 : ℝ) ^ (24 : ℝ) := by
        rw [bonfDivisorCap_11_1009_7, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [show 2 * 3 + 1 = 7 by decide, hD0_eq]
      have h1 := mul_le_mul_of_nonneg_right hc7 h10_364_nn
      exact h1.trans_eq (by rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num)
    have hcapU_le : (bonfDivisorCap 11 1009 (2 * 3) : ℝ) * D₀ ≤ (10 : ℝ) ^ (385 : ℝ) := by
      have hc6 : (bonfDivisorCap 11 1009 6 : ℝ) ≤ (10 : ℝ) ^ (21 : ℝ) := by
        rw [bonfDivisorCap_11_1009_6, show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [show 2 * 3 = 6 by decide, hD0_eq]
      have h1 := mul_le_mul_of_nonneg_right hc6 h10_364_nn
      exact h1.trans_eq (by rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num)
    have hL_sqf_le := twoStageLowerSieveSpec_squarefree_and_le (D_A := D_A) hz₀z (by decide : 11 ≤ 1009) hEven
      (by decide : 2 ≤ 1009) hD₀_gt1 hD₀_z1 hDL2_gt1
      (le_trans (by
        have hle : (z : ℝ) ≤ (z : ℝ) ^ (2 : ℕ) := le_self_pow₀ hz_gt1.le (by decide : 2 ≠ 0)
        exact hle) hDL2_z2)
      (by
        have h1 := mul_le_mul_of_nonneg_right hcapL_le hDL2_pos.le
        refine h1.trans_eq ?_
        dsimp [D_L2]; field_simp [h10_388_pos.ne'])
    have hU_sqf_le := twoStageUpperSubSieveFamily_squarefree_and_le (D_A := D_A) hz₀z (by decide : 11 ≤ 1009) hEven
      (by decide : 2 ≤ 1009) hD₀_gt1 hD_U2_gt1 (fun q hq => by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.pos
        have h1 := mul_le_mul_of_nonneg_right hcapU_le (div_nonneg hDU_pos.le hq_pos.le)
        have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
        refine h2.trans_eq ?_
        dsimp [D_U2, D_U]
        field_simp [hq_pos.ne', h10_385_pos.ne'])
    -- Stage 1 & Stage 2 Mertens conditions:
    have hM1 : AllLevelsMertensCond gTot (largeBlockPrimes N z₀ 1009) (1 + 1 / 75) := by
      have h := hMertens151 (largeBlockPrimes N z₀ 1009) fun p hp =>
        ⟨largeBlockPrimes_prime p hp, le_trans (by decide : 151 ≤ 1009) (Finset.mem_filter.mp hp).2⟩
      exact h
    have hM2 : AllLevelsMertensCond gTot (largeBlockPrimes N z z₀) (1 + 71 / 100000000) :=
      allLevelsMertensCond_from_ten_pow_28 hPrimePred1 (largeBlockPrimes N z z₀) fun p hp =>
        ⟨largeBlockPrimes_prime p hp, (Finset.mem_filter.mp hp).2⟩
    obtain ⟨hL_tot, hU_tot⟩ := twoStage_calibrated_totient_bounds hEven (by decide : 2 ≤ z₀) hz₀z
      hD₀_gt1 hD₀_z1 hD₀_z2 hs₀_eq hDL2_gt1 hDL2_z2 hsA_ge hDU_pos hDz_U hD_U2_gt1 hq_sq_ge hM1 hM2
    -- `hrec` already obtained above via `rec_panel_bound_of_ge`
    have hVN_pos : 0 < BuchstabSwitching.External.VN N z :=
      BuchstabSwitching.External.VN_pos_of_even z hEven
    have hcomb := combined_main_128panel_1_11_4830_lower L U hN1 hz2 (by norm_num) (by norm_num)
      hsA_ge le_rfl hlogz_ub le_rfl hlogDU_lb hVN_pos.le hL_tot hU_tot hrec
    have hA_main : BuchstabSwitching.External.VN N z * (1900 / 10000 : ℝ) ≤
        (∑ d ∈ L.Dset, L.lam d / (Nat.totient d : ℝ)) -
          ∑ q ∈ BuchstabSwitchingK2.midPrimes N z y,
            ((1 / 2 : ℚ) : ℝ) * ∑ d ∈ U.Dset q, U.lam q d / (Nat.totient (q * d) : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hVN_pos.le) hcomb
      norm_num
    -- Final arithmetic closing `PureGRHSqfreeConstRayMainTermLemma`:
    have hint_one : (∫ t in (0 : ℝ)..1, SmoothExplicitFormula.bochnerKernel t) = 1 :=
      SmoothExplicitFormula.integral_bochnerKernel
    have hVN_lb : (7 : ℝ) / Real.log (N : ℝ) ≤ BuchstabSwitching.External.VN N z := by
      have hvl := hVN_log hEven hz2000
      have h1 : (72 / 100 : ℝ) / Real.log (z : ℝ) ≤ BuchstabSwitching.External.VN N z :=
        (div_le_iff₀ hlogz_pos).mpr hvl
      push_cast at hlogz_ub
      have h2 : (72 / 100 : ℝ) / ((90910 / 1000000 : ℝ) * Real.log (N : ℝ)) ≤
          (72 / 100 : ℝ) / Real.log (z : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlogz_pos hlogz_ub
      have h3 : (7 : ℝ) / Real.log (N : ℝ) ≤
          (72 / 100 : ℝ) / ((90910 / 1000000 : ℝ) * Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ hlogN_pos (mul_pos (by norm_num) hlogN_pos)]
        linarith [hlogN_pos]
      exact (h3.trans h2).trans h1
    have hnet_main : (35 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤
        (N : ℝ) * (BuchstabSwitching.External.VN N z * (1900 / 10000 : ℝ)) - (1 / 2 : ℝ) * B_ub := by
      have hdiff : (5 / 1000 : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) ≤
          (N : ℝ) * (BuchstabSwitching.External.VN N z * (1900 / 10000 : ℝ)) - (1 / 2 : ℝ) * B_ub := by
        linarith
      have hmul : (35 / 1000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤
          (5 / 1000 : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) := by
        have h1 := mul_le_mul_of_nonneg_left hVN_lb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 1000) hNpos.le)
        exact (le_of_eq (by ring)).trans (h1.trans_eq (by ring))
      exact hmul.trans hdiff
    obtain ⟨hrem1, hrem2, hrem3⟩ := tail_explicit_remainders_le (D_A := D_A) rfl hN1 hlogN_ge hz2
      (Nat.le_ceil _) hden_le hDA_pos hDA_sqrt
    have hcert_diff := pureGRHTailRayCert_diff
    refine ⟨z, y, y, D_A, B_ub, L, U, hz2, hzy, le_rfl, hy3, hL_sqf_le.1, hU_sqf_le.1,
      hN40, hDA20, hDA_sqrt, hL_sqf_le.2, hU_sqf_le.2, hB_le, ?_⟩
    rw [hint_one, one_mul, hcert_diff]
    have hA_N := mul_le_mul_of_nonneg_left hA_main hNpos.le
    have hNN_pos : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := div_nonneg hNpos.le hlogN_pos.le
    linarith

/-- **Asymptotic Chen `1 + 2` Tail Theorem (`N ≥ 10 ^ 25000`) from Component Hypotheses**:
feeds `bochner_sqfree_const_sieveLemmas_of_components` and
`SmoothExplicitFormula.bochnerKernel_smoothExplicitFormula` directly into
`PureGRH.chen_above_sqfree_const_smooth_pure_grh`. -/
theorem chen_above_1e25000_pure_grh_of_components
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hPrimePred1 : ∀ {w z₁ : ℝ}, (10 : ℝ) ^ (20 : ℕ) ≤ w → w ≤ z₁ →
      |∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, (1 / ((p : ℝ) - 1)) -
          Real.log (Real.log z₁ / Real.log w)| ≤
        451 / (w ^ (1 / 4 : ℝ) * Real.log w))
    (hMertens151 : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 151 ≤ p) →
      BuchstabSwitching.AllLevelsMertensCond (fun p : ℕ => 1 / ((p : ℝ) - 1)) P (1 + 1 / 75))
    (hVN_log : ∀ {N y : ℕ}, Even N → 2000 ≤ y →
      (72 / 100 : ℝ) ≤ BuchstabSwitching.External.VN N y * Real.log (y : ℝ))
    (hB_side : ∀ N : ℕ, Even N → 10 ^ 25000 ≤ N →
      let z := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
      let y := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
      ∃ B_ub : ℝ,
        (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
          (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub ∧
        (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z) :
    ∀ N : ℕ, 10 ^ 25000 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hN hEven
  have hX : pureGRHTailRayCert.X_LS = 10 ^ 25000 := rayCert_X_LS_of_pow10_tp (k := 25000)
  rw [← hX] at hN
  exact PureGRH.chen_above_sqfree_const_smooth_pure_grh hGRH
    SmoothExplicitFormula.bochnerKernel_smoothExplicitFormula
    (bochner_sqfree_const_sieveLemmas_of_components hPrimePred1 hMertens151 hVN_log hB_side)
    N hN hEven

/-- **Live-Wired Pure-GRH Sieve Bundle (`X_tail = 10 ^ 25000`, `MertensAndEulerFromCesaro` discharged)**:
discharges all Mertens, prime-reciprocal panel, and `V_N(z)` hypotheses directly from `hGRH` via
`MertensAndEulerFromCesaro`, leaving ONLY the `B`-set upper bound `hB_side`. -/
theorem bochner_sqfree_const_sieveLemmas_of_B_side
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hB_side : ∀ N : ℕ, Even N → 10 ^ 25000 ≤ N →
      let z := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
      let y := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
      ∃ B_ub : ℝ,
        (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
          (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub ∧
        (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z) :
    PureGRH.PureGRHSqfreeConstSieveLemmas SmoothExplicitFormula.bochnerKernel
      (1 / 50) (47 / 10) ((10 : ℝ) ^ (40 : ℕ)) (3 / 2) 95 pureGRHTailRayCert :=
  bochner_sqfree_const_sieveLemmas_of_components
    (abs_sum_prime_inv_pred1_Ico_sub_le (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH))
    (allLevelsMertensCond_from_151_of_grh hGRH)
    (VN_even_mul_log_ge_of_grh hGRH)
    hB_side

/-- **Live-Wired Asymptotic Chen `1 + 2` Tail Theorem (`N ≥ 10 ^ 25000`, `MertensAndEulerFromCesaro` discharged)**:
depends ONLY on `hGRH : CitedPremises.UpstreamGRHPremise` and the `B`-set upper bound `hB_side`
(to be supplied by `SmoothedBSetDispersion`). -/
theorem chen_above_1e25000_pure_grh_of_B_side
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hB_side : ∀ N : ℕ, Even N → 10 ^ 25000 ≤ N →
      let z := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
      let y := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
      ∃ B_ub : ℝ,
        (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
          (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
            BuchstabSwitchingK2.External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub ∧
        (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z) :
    ∀ N : ℕ, 10 ^ 25000 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  chen_above_1e25000_pure_grh_of_components hGRH
    (abs_sum_prime_inv_pred1_Ico_sub_le (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH))
    (allLevelsMertensCond_from_151_of_grh hGRH)
    (VN_even_mul_log_ge_of_grh hGRH)
    hB_side

end TailRayAssembly

end

end BuchstabSwitchingK2.TailPureGRH
