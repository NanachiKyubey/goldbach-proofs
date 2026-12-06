import Goldbach.DoubleSieve5VarianceAuxBox
import Goldbach.DoubleSieve5VarianceAuxComb
import Goldbach.DoubleSieve5VarianceAuxStep
import Goldbach.DoubleSieve5VarianceAuxWindows
import Goldbach.DoubleSieve5VarianceAuxDeletion
import Goldbach.DoubleSieve5VarianceAuxPrime
import Goldbach.DoubleSieve5ProfilesAuxHalo
import Goldbach.DoubleSieve5ProfilesAuxPointwise
import Goldbach.DoubleSieve3WholeLow
import Goldbach.DoubleSieve3WholeNorm
import Goldbach.DoubleSieve3GapAuxModel

/-! Whole-factor norm, envelope and low arcs for either DS5 ramp. -/

namespace Goldbach.DS5Variance

open Finset PowerSavingShell SieveRangeShell DS5Plan
open scoped Classical

noncomputable section

private theorem primeSide_nu (p : Params) : srNu p.primeSide = 1 / 30 := by
  norm_num [srNu, Params.primeSide]

/-- The atomic part cancels exactly. The regularity of the profile transfers any common
prefix bound for the two models to the difference of the whole and step transforms. -/
theorem profile_diff_le {R ρ : DSWeight} {X : ℕ} (p : Params) {C : ℝ}
    (hρ : ∀ n ∈ Icc 1 (Y X), 0 ≤ ρ X n ∧ ρ X n ≤ C)
    (hvar : ∑ n ∈ Icc 1 (Y X), |ρ X (n + 1) - ρ X n| ≤ C)
    (hX : 1 ≤ X) (d : ℕ) (α : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hp : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
      ‖expSum (unitDensity d) N α - expSum (model (srR₀ X p.primeSide)) N α‖ ≤ E) :
    ‖whole R ρ X p α - step R ρ X d α‖ ≤ 2 * C * E := by
  let a (n : ℕ) := (unitDensity d n - model (srR₀ X p.primeSide) n) * e (n * α)
  let f (n : ℕ) := ρ X (max 1 n)
  have hY : 1 ≤ Y X := by unfold Y; omega
  have hset (N : ℕ) : Ioc 0 N = Icc 1 N := by
    ext n
    simp only [mem_Ioc, mem_Icc]
    omega
  have heq : whole R ρ X p α - step R ρ X d α = ∑ n ∈ Ioc 0 (Y X), a n * (f n : ℂ) := by
    rw [hset]
    simp only [whole, step, expSum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn1 := (mem_Icc.mp hn).1
    simp only [center, hn, if_true, dsWC, a, model, f, max_eq_right hn1]
    push_cast
    ring
  have hpre (N : ℕ) (_ : 0 ≤ N) (hN : N ≤ Y X) :
      ‖∑ n ∈ Ioc 0 N, a n‖ ≤ E := by
    rw [hset]
    by_cases hN0 : N = 0
    · simpa [hN0] using hE
    · simpa only [a, expSum, ← sum_sub_distrib, sub_mul] using hp N (by omega) hN
  have hvar' : ∑ n ∈ Ico 0 (Y X), |f (n + 1) - f n| ≤ C := by
    have he : Ico 0 (Y X) = insert 0 (Ico 1 (Y X)) := by
      ext n
      simp only [mem_Ico, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    simp only [f, max_self, max_eq_left (Nat.zero_le 1), sub_self, abs_zero, zero_add]
    calc _ = ∑ n ∈ Ico 1 (Y X), |ρ X (n + 1) - ρ X n| := by
           refine sum_congr rfl fun n hn => ?_
           have hn1 := (mem_Ico.mp hn).1
           rw [max_eq_right hn1, max_eq_right (by omega : 1 ≤ n + 1)]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun _ _ _ => abs_nonneg _)).trans hvar
  have hf : |f (Y X)| ≤ C := by
    have hval := hρ (Y X) (mem_Icc.mpr ⟨hY, le_rfl⟩)
    simpa [f, max_eq_right hY, abs_of_nonneg hval.1] using hval.2
  rw [heq]
  refine (DoubleSieve3Gap.abel_bound a f (Nat.zero_le _) hpre).trans ?_
  calc _ ≤ E * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) hE
    _ = _ := by ring

/-- Lemma W1: the global square norm of the centred overshoot weight. -/
theorem whole_norm {R ρ : DSWeight} {B : ℝ} (hB : 0 < B)
    (hBasic : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |R X n| ≤ B * L X)
    (hReg : ProfileRegular ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Params, sr2Eventually fun X =>
      gridMean (P X) (grid (P X)) (whole R ρ X p) ≤ C * x X * L X ^ 2 := by
  obtain ⟨Cρ, hCρ, Xρ, hXρ, hρX⟩ := hReg
  obtain ⟨Xr, hXr, hR⟩ := hBasic
  obtain ⟨C, hC, hSelberg⟩ := selbergGLog
  let K := 4 * B ^ 2 + 2 * Cρ ^ 2 * (2 * C + 1)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun p => ?_⟩
  obtain ⟨Xe, hXe, hBudget⟩ := ps_log_budget_of 36 (1 / 2) 4 (by norm_num)
  refine ⟨max Xe (max Xρ Xr), hXe.trans (le_max_left _ _), fun X hX => ?_⟩
  have hXρ' : Xρ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXr' : Xr ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  let R₀ := srR₀ X p.primeSide
  have hRpos : 1 ≤ R₀ := SieveRangeShell.cutoff_pos hX1 p.primeSide
  have hR2 : (R₀ : ℝ) ^ 2 ≤ Real.sqrt (x X) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg R₀) (cutoff_le_quarter hX1 p.primeSide) 2).trans_eq (by
      rw [← Real.rpow_mul_natCast hx.le, Real.sqrt_eq_rpow]
      norm_num)
  have hW2 : weightBound R₀ ^ 2 ≤ 9 * L X ^ 4 :=
    (pow_le_pow_left₀ (by unfold weightBound; positivity) (cutoff_weight_le hX1 p.primeSide) 2).trans_eq
      (by ring)
  have hbudget : 36 * L X ^ 4 ≤ Real.sqrt (x X) := by
    rw [Real.sqrt_eq_rpow]
    simpa using hBudget X (by omega)
  have hError : 4 * ((R₀ : ℝ) * weightBound R₀) ^ 2 ≤ x X := calc
    _ = 4 * ((R₀ : ℝ) ^ 2 * weightBound R₀ ^ 2) := by rw [mul_pow]
    _ ≤ 4 * (Real.sqrt (x X) * (9 * L X ^ 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hR2 hW2 (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
    _ = (36 * L X ^ 4) * Real.sqrt (x X) := by ring
    _ ≤ Real.sqrt (x X) * Real.sqrt (x X) := mul_le_mul_of_nonneg_right hbudget (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hx.le
  have hModel : ∑ n ∈ Icc 1 (Y X), ‖model R₀ n‖ ^ 2 ≤
      (Y X : ℝ) * (C * L X) + 2 * ((R₀ : ℝ) * weightBound R₀) ^ 2 := by
    have hG := (hSelberg R₀ hRpos).trans
      (mul_le_mul_of_nonneg_left (cutoff_log_le hX1 p.primeSide) hC.le)
    exact (modelL2Bound R₀ (Y X) (weightBound R₀) hRpos (ps_model_weights_of R₀ hRpos).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg _)) le_rfl)
  have hRsq (n : ℕ) (hn : n ∈ Icc 1 (Y X)) : R X n ^ 2 ≤ (B * L X) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hR X hXr' n hn) 2
  have hρsq (n : ℕ) (hn : n ∈ Icc 1 (Y X)) : ρ X n ^ 2 ≤ Cρ ^ 2 := by
    obtain ⟨h0, h1⟩ := (hρX X hXρ').1 n hn
    exact pow_le_pow_left₀ h0 h1 2
  have hpt : ∀ n ∈ Icc 1 (Y X), ‖center R ρ X p n‖ ^ 2 ≤
      2 * ((B * L X) ^ 2 + Cρ ^ 2 * ‖model R₀ n‖ ^ 2) := fun n hn => by
    have e : center R ρ X p n = ((R X n : ℝ) : ℂ) +
        (-(((ρ X n : ℝ) : ℂ) * model R₀ n)) := by
      simp only [center, hn, if_true, model]
      push_cast
      ring
    rw [e]
    refine (Fourier.norm_add_sq_le_two _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (add_le_add (hRsq n hn)
      (mul_le_mul_of_nonneg_right (hρsq n hn) (sq_nonneg _))) (by norm_num)
  have hsum : ∑ n ∈ Icc 1 (Y X), ‖center R ρ X p n‖ ^ 2 ≤
      2 * ((Y X : ℝ) * (B * L X) ^ 2 + Cρ ^ 2 * ∑ n ∈ Icc 1 (Y X), ‖model R₀ n‖ ^ 2) := by
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum]
    simp
  have hErr' : x X ≤ x X * L X ^ 2 := le_mul_of_one_le_right hx.le (one_le_pow₀ hL)
  have hxL : x X * L X ≤ x X * L X ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hx.le
  calc gridMean (P X) (grid (P X)) (whole R ρ X p)
      = ∑ n ∈ Icc 1 (Y X), ‖center R ρ X p n‖ ^ 2 := full_grid_parseval X _
    _ ≤ 2 * ((Y X : ℝ) * (B * L X) ^ 2 + Cρ ^ 2 * ∑ n ∈ Icc 1 (Y X), ‖model R₀ n‖ ^ 2) := hsum
    _ ≤ 2 * ((2 * x X) * (B * L X) ^ 2 + Cρ ^ 2 * ((2 * x X) * (C * L X) + x X / 2)) := by
        rw [hY] at hModel ⊢
        gcongr
        linarith
    _ = 4 * B ^ 2 * (x X * L X ^ 2) + 2 * Cρ ^ 2 * (2 * C * (x X * L X) + x X / 2) := by ring
    _ ≤ 4 * B ^ 2 * (x X * L X ^ 2) + 2 * Cρ ^ 2 * (2 * C * (x X * L X ^ 2) + x X * L X ^ 2) := by
        gcongr
        linarith
    _ = K * x X * L X ^ 2 := by dsimp only [K]; ring


theorem whole_envelope {R ρ : DSWeight} (hReg : ProfileRegular ρ) (p : Params) :
    sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
      ∀ d : ℕ, 1 ≤ d → d ≤ X →
        ‖whole R ρ X p (α_k X k) - step R ρ X d (α_k X k)‖ ≤
          x X ^ (2 * srEps p.primeSide) * (x X / B_k X k) := by
  obtain ⟨Cρ, hCρ, Xρ, hXρ, hρX⟩ := hReg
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
  have hdiff := profile_diff_le (R := R) p hρn hρv hX1 d (α_k X k) hE0
    (fun N hN hNY => hEnv X hXe' k hk hB d hd hdX N hN hNY)
  have hbudget : 2 * Cρ ≤ x X ^ srEps p.primeSide := by
    simpa [abs_of_pos hCρ] using hBudget X hXb'
  calc _ ≤ 2 * Cρ * E := hdiff
    _ ≤ x X ^ srEps p.primeSide * E := mul_le_mul_of_nonneg_right hbudget hE0
    _ = x X ^ (2 * srEps p.primeSide) * (x X / B_k X k) := by
        unfold E srEnvelope
        rw [← mul_assoc, ← Real.rpow_add hx, two_mul]


/-- For `X ≥ 4`: `0 < B_min`, the width `B_min / x` is at most `1/2`, and a step `d ≤ B_min` is at most `X`
with `max (B_min/x) (d/x) = B_min/x`. -/
lemma bmin_facts (p : Params) {X : ℕ} (hX : 4 ≤ X) :
    0 ≤ srBmin X p.primeSide / x X ∧ srBmin X p.primeSide / x X ≤ 1 / 2 ∧
      ∀ d : ℕ, (d : ℝ) ≤ srBmin X p.primeSide → d ≤ X ∧
        max (srBmin X p.primeSide / x X) ((d : ℝ) / x X) = srBmin X p.primeSide / x X := by
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := one_le_x hX1
  have hx : 0 < x X := zero_lt_one.trans_le hx1
  set Bm := srBmin X p.primeSide with hBmdef
  have hBm : Bm = x X ^ (1 / 60 : ℝ) := by
    rw [hBmdef, srBmin, primeSide_nu]
    norm_num
  have hBm0 : 0 < Bm := hBm ▸ Real.rpow_pos_of_pos hx _
  -- `B_min ≤ √x ≤ x/2` for `x ≥ 4`
  have hBsqrt : Bm ≤ Real.sqrt (x X) := by
    rw [hBm, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hx4 : (4 : ℝ) ≤ x X := by
    change (4 : ℝ) ≤ (X : ℝ)
    exact_mod_cast hX
  have hsqrt : Real.sqrt (x X) ≤ x X / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith only [hx4]
  refine ⟨div_nonneg hBm0.le hx.le, ?_, fun d hdB => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hx]
    linarith only [hBsqrt, hsqrt]
  · have h : (d : ℝ) ≤ x X := hdB.trans (hBsqrt.trans (hsqrt.trans (half_le_self hx.le)))
    have h' : (d : ℝ) ≤ (X : ℝ) := h
    exact_mod_cast h'
  · exact max_eq_left (div_le_div_of_nonneg_right hdB hx.le)

/-- Lemma W4 from the step-window bound in the range where it is used: large `X`, steps
`1 ≤ d ≤ B_min = x^{1/60}`, width `B_min / x`, the full grid and `Z = St_d`. -/
theorem whole_low_core {R ρ : DSWeight} (hReg : ProfileRegular ρ) (p : Params)
    {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hwin : sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ srBmin X p.primeSide →
      gridMean (P X) (srWitness X (grid (P X)) d (srBmin X p.primeSide / x X))
          (step R ρ X d) ≤
        C * x X * L X ^ K * (srBmin X p.primeSide / x X + x X ^ (-(1 / 8 : ℝ)))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, DS5Plan.Targets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (whole R ρ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xw, hXw, hwinX⟩ := hwin
  obtain ⟨Cρ, hCρ, Xρ, hXρ, hρX⟩ := hReg
  obtain ⟨Cm, hCm, hpre⟩ := DsA2.prefix_arc_le
  obtain ⟨Xm, hXm, hpreX⟩ := hpre p.primeSide
  set D₀ : ℝ := 2 * Cρ * (7 + Cm) with hD₀
  obtain ⟨Xa, -, hBa⟩ := ps_log_budget_of (8 * C) (1 / 10) K (by norm_num)
  obtain ⟨Xb, -, hBb⟩ := ps_log_budget_of (4 * D₀ ^ 2) (1 / 2) 6 (by norm_num)
  refine ⟨max (max Xw Xρ) (max Xm (max Xa Xb)),
    hXw.trans ((le_max_left _ _).trans (le_max_left _ _)), fun X hX A _ => ?_⟩
  simp only [max_le_iff] at hX
  obtain ⟨⟨hxw, hxρ⟩, hxm, hxa, hxb⟩ := hX
  have hX3 : 3 ≤ X := hXw.trans hxw
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := one_le_x hX1
  have hx : 0 < x X := zero_lt_one.trans_le hx1
  have hL1 : 1 ≤ L X := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL1
  set Bm := srBmin X p.primeSide with hBmdef
  have hBm : Bm = x X ^ (1 / 60 : ℝ) := by
    rw [hBmdef, srBmin, primeSide_nu]
    norm_num
  have hBm0 : 0 < Bm := hBm ▸ Real.rpow_pos_of_pos hx _
  have hR₀ : (srR₀ X p.primeSide : ℝ) ≤ x X ^ (1 / 30 : ℝ) := by
    unfold srR₀
    rw [primeSide_nu]
    exact Nat.floor_le (Real.rpow_nonneg hx.le _)
  obtain ⟨hρn, hρv⟩ := hρX X hxρ
  set M := ⌊Bm⌋₊ with hMdef
  set w := Bm / x X with hwdef
  set low := (grid (P X)).filter fun k => ¬ Bm ≤ B_k X k with hlowdef
  set qk : ℕ → ℕ := fun k => (chosenArc X k).val.q with hqk
  set D : ℝ := D₀ * L X ^ 3 * x X ^ (1 / 20 : ℝ) with hD
  have hx20 : 0 ≤ x X ^ (1 / 20 : ℝ) := Real.rpow_nonneg hx.le _
  have hL3 : 1 ≤ L X ^ 3 := one_le_pow₀ hL1
  -- pointwise: the step of a low-arc point, its witness set, the comparison
  have hpoint : ∀ k ∈ low, qk k ∈ Icc 1 M ∧ k ∈ srWitness X (grid (P X)) (qk k) w ∧
      ‖whole R ρ X p (α_k X k)‖ ^ 2 ≤
        2 * ‖step R ρ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2 := by
    intro k hk
    obtain ⟨hkg, hklow⟩ := mem_filter.mp hk
    obtain ⟨hq1, hqlt, htorus⟩ := DsA2.low_arc_witness hX3 hklow
    have harc : Arc (Q X) (α_k X k) (chosenArc X k).val := (chosenArc X k).property hX3
    have hqM : qk k ≤ M := Nat.le_floor hqlt.le
    have hq60 : ((qk k : ℕ) : ℝ) ≤ x X ^ (1 / 60 : ℝ) := hBm ▸ hqlt.le
    have hqR : qk k ≤ srR₀ X p.primeSide := by
      unfold srR₀
      rw [primeSide_nu]
      exact Nat.le_floor (hq60.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
    have hq3 : ((qk k : ℕ) : ℝ) ^ 3 ≤ x X ^ (1 / 20 : ℝ) := by
      calc ((qk k : ℕ) : ℝ) ^ 3 ≤ (x X ^ (1 / 60 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hq60 3
        _ = x X ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
            norm_num
    have hE : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
        ‖expSum (unitDensity (qk k)) N (α_k X k) -
            expSum (model (srR₀ X p.primeSide)) N (α_k X k)‖ ≤
          (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ) := by
      intro N hN _
      refine (hpreX X hxm _ _ harc hqR N hN).trans ?_
      have h30 : x X ^ (1 / 30 : ℝ) ≤ x X ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have ha : 7 * ((qk k : ℕ) : ℝ) ^ 3 ≤ 7 * (L X ^ 3 * x X ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hq3.trans (le_mul_of_one_le_left hx20 hL3)) (by norm_num)
      have hb : Cm * L X ^ 3 * (srR₀ X p.primeSide : ℝ) ≤ Cm * L X ^ 3 * x X ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left (hR₀.trans h30) (by positivity)
      linarith only [ha, hb]
    have hdiff := profile_diff_le (R := R) p hρn hρv hX1 (qk k) (α_k X k)
      (by positivity : 0 ≤ (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ)) hE
    have hD' : ‖whole R ρ X p (α_k X k) - step R ρ X (qk k) (α_k X k)‖ ≤ D := by
      refine hdiff.trans_eq ?_
      rw [hD, hD₀]
      ring
    have htri : ‖whole R ρ X p (α_k X k)‖ ≤ ‖step R ρ X (qk k) (α_k X k)‖ + D := by
      calc ‖whole R ρ X p (α_k X k)‖
          = ‖step R ρ X (qk k) (α_k X k) +
              (whole R ρ X p (α_k X k) - step R ρ X (qk k) (α_k X k))‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hD' _)
    refine ⟨mem_Icc.mpr ⟨hq1, hqM⟩, mem_filter.mpr ⟨hkg, htorus⟩, ?_⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖step R ρ X (qk k) (α_k X k)‖ - D)]
  -- summation over the low arcs
  have hsum : ∑ k ∈ low, ‖whole R ρ X p (α_k X k)‖ ^ 2 ≤
      2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
          ‖step R ρ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
    calc ∑ k ∈ low, ‖whole R ρ X p (α_k X k)‖ ^ 2
        ≤ ∑ k ∈ low, (2 * ‖step R ρ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2) :=
          sum_le_sum fun k hk => (hpoint k hk).2.2
      _ = 2 * ∑ k ∈ low, ‖step R ρ X (qk k) (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hcover := DsA2.sum_le_sum_cover low (Icc 1 M) (fun q => srWitness X (grid (P X)) q w)
            qk (fun q k => ‖step R ρ X q (α_k X k)‖ ^ 2) (fun _ _ => sq_nonneg _)
            (fun k hk => ⟨(hpoint k hk).1, (hpoint k hk).2.1⟩)
          linarith only [hcover]
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hcard : (low.card : ℝ) ≤ (P X : ℝ) := by
    have h := card_le_card (filter_subset (fun k => ¬ Bm ≤ B_k X k) (grid (P X)))
    rw [grid, card_range] at h
    exact_mod_cast h
  have hwinq : ∀ q ∈ Icc 1 M,
      (∑ k ∈ srWitness X (grid (P X)) q w, ‖step R ρ X q (α_k X k)‖ ^ 2) / (P X : ℝ) ≤
        C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
    have hqB : (q : ℝ) ≤ Bm := (Nat.cast_le.mpr hqM).trans (Nat.floor_le hBm0.le)
    exact hwinX X hxw q hq1 hqB
  have hmean : gridMean (P X) low (whole R ρ X p) ≤
      2 * ((M : ℝ) * (C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))))) + 2 * D ^ 2 := by
    have h1 : gridMean (P X) low (whole R ρ X p) =
        (∑ k ∈ low, ‖whole R ρ X p (α_k X k)‖ ^ 2) / (P X : ℝ) := rfl
    rw [h1]
    calc (∑ k ∈ low, ‖whole R ρ X p (α_k X k)‖ ^ 2) / (P X : ℝ)
        ≤ (2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
            ‖step R ρ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2)) / (P X : ℝ) :=
          div_le_div_of_nonneg_right hsum hP.le
      _ = 2 * ∑ q ∈ Icc 1 M, (∑ k ∈ srWitness X (grid (P X)) q w,
            ‖step R ρ X q (α_k X k)‖ ^ 2) / (P X : ℝ) +
            (low.card : ℝ) / (P X : ℝ) * (2 * D ^ 2) := by
          rw [add_div, mul_div_assoc, sum_div]
          ring
      _ ≤ 2 * ∑ _q ∈ Icc 1 M, C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) +
            1 * (2 * D ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum hwinq) (by norm_num))
            (mul_le_mul_of_nonneg_right ((div_le_one hP).mpr hcard) (by positivity))
      _ = _ := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, one_mul]
  have hBa' : 8 * C * L X ^ K ≤ x X ^ (1 / 10 : ℝ) := by
    have h := hBa X hxa
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 8 * C)] at h
  have hBb' : 4 * D₀ ^ 2 * L X ^ 6 ≤ x X ^ (1 / 2 : ℝ) := by
    have h := hBb X hxb
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * D₀ ^ 2)] at h
  have hsub : ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) ⊆ low :=
    filter_subset_filter _ (by unfold srSpec; exact filter_subset _ _)
  calc gridMean (P X) ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) (whole R ρ X p)
      ≤ gridMean (P X) low (whole R ρ X p) := Rows.gridMean_mono (P X) hsub _
    _ ≤ _ := hmean
    _ ≤ _ := DsA2.low_numeric hx1 hL0 hC hBm (Nat.floor_le hBm0.le) hBa' hBb'

/-- The low-arc bound from the step-window mass and regularity of the profile. -/
theorem whole_low_of_window {R ρ : DSWeight} (hW : dsWholeWindow (step R ρ)) (hReg : ProfileRegular ρ) :
    ∀ p : Params, sr2Eventually fun X => ∀ A : Finset ℕ, DS5Plan.Targets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (whole R ρ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  intro p
  obtain ⟨C, K, hC, hwin⟩ := hW
  refine whole_low_core (K := K) hReg p hC ⟨4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hw0, hw2, hsteps⟩ := bmin_facts p hX
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have h := hwin X d (by omega) hd hdX (srBmin X p.primeSide / x X) (grid (P X))
    (step R ρ X d) hw0 hw2 (subset_refl _)
    (fun k _ => by linarith only [norm_nonneg (step R ρ X d (α_k X k))])
  rwa [hmax] at h



/-- Build all four whole-factor fields from the restricted-window estimate. -/
theorem wholeOK_of_window {R ρ : DSWeight} {B : ℝ} (hB : 0 < B)
    (hBasic : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |R X n| ≤ B * L X)
    (hReg : ProfileRegular ρ) (hWindow : dsWholeWindow (step R ρ)) :
    WholeOK (whole R ρ) (step R ρ) := by
  refine ⟨whole_norm hB hBasic hReg, whole_low_of_window hWindow hReg, ?_, hWindow⟩
  refine ⟨fun p => 2 * srEps p.primeSide, fun p => ⟨?_, le_rfl, whole_envelope hReg p⟩⟩
  linarith [eps_pos p.primeSide]

theorem wholeOK_of_stepVariance {R ρ : DSWeight} {B t : ℝ} (hB : 0 < B) (ht : 1 / 8 ≤ t)
    (hBasic : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |R X n| ≤ B * L X)
    (hReg : ProfileRegular ρ) (hV : StepVariance (step R ρ) t) :
    WholeOK (whole R ρ) (step R ρ) :=
  wholeOK_of_window hB hBasic hReg (wholeWindow_of_stepVariance ht hV)

open DS5Profile in
private theorem positiveUndeleted_stepVariance (H : DirichletLZerosOnLine) {g : Layout} {τ : Table}
    (hτ : TableOK τ) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, 0 ≤ w X n ∧ w X n ≤ 1)
    (hlip : ∀ X, 16 ≤ X → ∀ n, |w X (n + 1) - w X n| ≤ 524288 / x X)
    (hs : ∀ X, 16 ≤ X → ∀ n, w X n ≠ 0 → X / 8 < n ∧ n ≤ Y X)
    (hReg : ProfileRegular (positiveProfile neg g τ w)) :
    StepVariance (step (positiveUndeleted neg g τ w) (positiveProfile neg g τ w)) g.cutoff := by
  obtain ⟨CW, K, hCW, Xw, _, hchar⟩ := positiveUndeleted_character_windows H hτ ht ht' neg
    (fun X n => by simpa [abs_of_nonneg (hw X n).1] using (hw X n).2) hlip hs
  obtain ⟨Cρ, hCρ, Xρ, _, hreg⟩ := hReg
  let B : ℝ := 600000
  refine ⟨Ds3V.CT CW Cρ (2 * B), K + 3, ?_, max 16 (max Xw Xρ), by omega, ?_⟩
  · unfold Ds3V.CT B
    positivity
  intro X hX d len hd hl hdl
  have hX16 : 16 ≤ X := (le_max_left ..).trans hX
  have hXw : Xw ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXρ : Xρ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let _ : NeZero d := ⟨by omega⟩
  have hx : 1 < x X := Nat.one_lt_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans hx
  have ht₀ : 0 ≤ g.cutoff := by linarith
  have hZ : 0 < x X ^ g.cutoff := Real.rpow_pos_of_pos hx₀ _
  have hZX : x X ^ g.cutoff ≤ x X := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx.le (show g.cutoff ≤ 1 by linarith))
  obtain ⟨hρsup, hρvar⟩ := hreg X hXρ
  refine step_variance_of_character_windows hX16 hd hl hdl hCW hZ hZX
    (fun n => positiveUndeleted_abs_le hτ neg hw (by omega : 1 ≤ X) n) ?_ ?_ hρvar ?_
  · intro n hn
    obtain ⟨hw₀, hn₀, hrough⟩ := positiveUndeleted_rough hn
    refine ⟨hn₀, (hs X hX16 n hw₀).2, fun p hp hpn => ?_⟩
    have hXY : x X ≤ x (Y X) := Nat.cast_le.mpr (by unfold Y; omega)
    exact (Real.rpow_le_rpow hx₀.le hXY ht₀).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hrough p hp hpn)))
  · intro n
    by_cases hn : n ∈ Icc 1 (Y X)
    · obtain ⟨h₀, h₁⟩ := hρsup n hn
      rwa [abs_of_nonneg h₀]
    · have hw₀ : w X n = 0 := by
        by_contra hne
        obtain ⟨hlo, hhi⟩ := hs X hX16 n hne
        exact hn (mem_Icc.mpr ⟨by omega, hhi⟩)
      simp [positiveProfile, hw₀, hCρ.le]
  · exact hchar X hXw d (d * len) ((Nat.le_mul_of_pos_right _ hl).trans hdl) (Nat.mul_pos hd hl) hdl

private theorem ramp_succ_abs_le {X : ℕ} (hX : 16 ≤ X) (lo hi : ℝ) (n : ℕ) :
    |ramp lo hi (epsShoulder X) (↑(n + 1 : ℕ)) - ramp lo hi (epsShoulder X) n| ≤ 524288 / x X := by
  have he := ramp_abs_sub_le (lo := lo) (hi := hi) (epsShoulder_pos (X := X) (by omega)) (↑(n + 1 : ℕ)) n
  simpa [epsShoulder, Nat.cast_add, add_sub_cancel_left, one_div_div] using he

open DS5Profile in
theorem leftPositive_stepVariance (H : DirichletLZerosOnLine) {M : Table} (hM : TableOK M) :
    StepVariance (step (leftPositiveWeight M) (leftPositiveProfile M)) leftLayout.cutoff := by
  have ht : 1 / 8 < leftLayout.cutoff := by norm_num [leftLayout, Layout.cutoff]
  have ht' : leftLayout.cutoff < 1 / 7 := by norm_num [leftLayout, Layout.cutoff]
  have hw : ∀ X n, 0 ≤ rampLeft X n ∧ rampLeft X n ≤ 1 := fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩
  refine stepVariance_squarefree hM false (by linarith) hw ?_
  exact positiveUndeleted_stepVariance H hM ht ht' false hw
    (fun X hX n => ramp_succ_abs_le hX (x X / 4) (x X / 2) n)
    (fun _ hX _ hn => rampLeft_support (by omega) hn) (leftPositiveProfile_regular hM)

open DS5Profile in
theorem rightPositive_stepVariance (H : DirichletLZerosOnLine) {Wp : Table} (hWp : TableOK Wp) :
    StepVariance (step (rightPositiveWeight Wp) (rightPositiveProfile Wp)) rightLayout.cutoff := by
  have ht : 1 / 8 < rightLayout.cutoff := by norm_num [rightLayout, Layout.cutoff]
  have ht' : rightLayout.cutoff < 1 / 7 := by norm_num [rightLayout, Layout.cutoff]
  have hw : ∀ X n, 0 ≤ rampRight X n ∧ rampRight X n ≤ 1 := fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩
  refine stepVariance_squarefree hWp true (by linarith) hw ?_
  exact positiveUndeleted_stepVariance H hWp ht ht' true hw
    (fun X hX n => ramp_succ_abs_le hX (x X / 2 - epsShoulder X) (x X + epsShoulder X) n)
    (fun _ hX _ hn => rampRight_support (by omega) hn) (rightPositiveProfile_regular hWp)

open DS5Profile in
theorem leftPositive_wholeOK (H : DirichletLZerosOnLine) {M : Table} (hM : TableOK M) :
    WholeOK (whole (leftPositiveWeight M) (leftPositiveProfile M))
      (step (leftPositiveWeight M) (leftPositiveProfile M)) :=
  wholeOK_of_stepVariance (by norm_num : (0 : ℝ) < 600000) (by norm_num [leftLayout, Layout.cutoff])
    ⟨3, le_rfl, fun _ hX n _ => positiveWeight_abs_le hM false (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩) (by omega) n⟩
    (leftPositiveProfile_regular hM) (leftPositive_stepVariance H hM)

open DS5Profile in
theorem rightPositive_wholeOK (H : DirichletLZerosOnLine) {Wp : Table} (hWp : TableOK Wp) :
    WholeOK (whole (rightPositiveWeight Wp) (rightPositiveProfile Wp))
      (step (rightPositiveWeight Wp) (rightPositiveProfile Wp)) :=
  wholeOK_of_stepVariance (by norm_num : (0 : ℝ) < 600000) (by norm_num [rightLayout, Layout.cutoff])
    ⟨3, le_rfl, fun _ hX n _ => positiveWeight_abs_le hWp true (fun _ _ => ⟨ramp_nonneg .., ramp_le_one ..⟩) (by omega) n⟩
    (rightPositiveProfile_regular hWp) (rightPositive_stepVariance H hWp)

end

end Goldbach.DS5Variance

namespace Goldbach

open DS5Plan DS5Profile DS5Variance

/-- The signed-table certificate supplies the pointwise comparison, profile prices and
all four whole-factor fields for the same pair of fixed-ramp compensations. -/
theorem ds5_profiles_and_whole_factors : DS5Plan.profilesAndWholeFactors := by
  intro H M Wp Qp c hc
  refine ⟨leftPositiveWeight M, rightPositiveWeight Wp, leftPositiveProfile M, rightPositiveProfile Wp,
    positivePointwiseInputs hc, positiveProfile_bounds hc.layout.1 hc.layout.2.1,
    leftPositive_wholeOK H hc.layout.1, rightPositive_wholeOK H hc.layout.2.1⟩

end Goldbach
