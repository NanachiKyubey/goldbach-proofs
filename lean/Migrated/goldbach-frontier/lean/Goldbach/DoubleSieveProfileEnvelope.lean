import Goldbach.DoubleSieveProfileRegular
import Goldbach.SieveRangeShell
import Goldbach.SieveRangeLevelsAuxArc
import Goldbach.SieveRangeLevelsAuxFourier

/-! # Double sieve · A1: `ds_R_envelope` (PLAN Lemma W2)

The stage-1 step envelope `sr_step_envelope_of` holds for every prefix length `N ≤ Y`
(`prefix_envelope`, a copy of the stage-1 proof with `Y X` replaced by `N`: the model major-arc
bound is uniform in `N`, the geometric sum is `≤ min(N, 2/‖e β - 1‖)`, and `unit_expSum_le` is
stated for every prefix). Abel summation against the profile `ρ` (`ds_rho_regular_of`: `ρ(Y) = 0`,
total variation `≤ C₁`) gives the envelope `2 C₁ x^ε x/B ≤ x^{2ε} x/B`. -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace DsA1

private lemma arc_denom_le_sqrt' {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    (d.q : ℝ) ≤ Real.sqrt (x X) :=
  (Nat.cast_le.mpr hd.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))

private lemma arc_beta_half' {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    |d.β| ≤ 1 / 2 := by
  have hq : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hd.1
  have hQ : (1 : ℝ) ≤ Q X := Nat.one_le_cast.mpr (hd.1.trans hd.2.1)
  exact hd.2.2.2.1.trans (one_div_le_one_div_of_le (by norm_num)
    ((show 2 ≤ (Q X : ℝ) + 1 by linarith).trans (le_mul_of_one_le_right (by positivity) hq)))

private lemma cast_Y' (X : ℕ) : (Y X : ℝ) = 2 * x X := by simp [Y, x]

private lemma cutoff_le_sqrt' {X : ℕ} (hX : 1 ≤ X) (p : SRParams) :
    (srR₀ X p : ℝ) ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact (cutoff_le_quarter hX p).trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_x hX) (by norm_num))

/-- The truncated main term of a prefix of length `N`. -/
def truncN (X : ℕ) (p : SRParams) (d : ArcData) (N : ℕ) : ℂ :=
  (if d.q ≤ srR₀ X p then muOverPhi d.q else 0) * expSum (fun _ => 1) N d.β

private lemma model_arc_error_N :
    ∃ C : ℝ, 0 < C ∧ ∀ p : SRParams, ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      ∀ (α : ℝ) (d : ArcData), Arc (Q X) α d → ∀ N : ℕ, 1 ≤ N →
      ‖expSum (model (srR₀ X p)) N α - truncN X p d N‖ ≤
        C * L X ^ 3 * Real.sqrt (x X) := by
  obtain ⟨C, hC, hModel⟩ := modelMajorArcBoundSharp
  obtain ⟨X₁, hX₁, hBudget⟩ := ps_log_budget_of 2 (1 / 4) 0 (by norm_num)
  refine ⟨9 * C, by positivity, fun p => ⟨X₁, hX₁, ?_⟩⟩
  intro X hX α d hd N hN
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hq : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hd.1
  have hqS := arc_denom_le_sqrt' hd
  have hR := cutoff_pos hX1 p
  have hRS := cutoff_le_sqrt' hX1 p
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBudget' : 2 ≤ x X ^ (1 / 4 : ℝ) := by simpa using hBudget X hX
  have htwice : 2 * (srR₀ X p : ℝ) ≤ (Q X : ℝ) + 1 := calc
    _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (1 / 4 : ℝ) :=
      mul_le_mul hBudget' (cutoff_le_quarter hX1 p) (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = Real.sqrt (x X) := by rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num
    _ ≤ _ := hQlt.le
  have hβ : |d.β| ≤ 1 / (2 * (d.q : ℝ) * srR₀ X p) := by
    refine hd.2.2.2.1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    calc
      _ = (2 * (srR₀ X p : ℝ)) * d.q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htwice (Nat.cast_nonneg _)
  have hlog : 1 + Real.log (d.q : ℝ) ≤ L X :=
    one_add_log_le_L hd.1 ((hqS.trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX1)))).trans
      (by linarith only [hx]))
  have hbracket : (srR₀ X p : ℝ) / d.q + ((srR₀ X p : ℝ) + d.q) * (1 + Real.log d.q) ≤
      3 * L X * Real.sqrt (x X) := by
    have hquot : (srR₀ X p : ℝ) / d.q ≤ Real.sqrt (x X) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hd.1)).mpr
        (hRS.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hq))
    calc
      _ ≤ Real.sqrt (x X) * L X + (Real.sqrt (x X) + Real.sqrt (x X)) * L X :=
        add_le_add (hquot.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_L hX1)))
          (mul_le_mul (add_le_add hRS hqS) hlog
            (by linarith only [Real.log_natCast_nonneg d.q]) (by positivity))
      _ = _ := by ring
  rw [hd.2.2.2.2, Exc.expSum_add_int, truncN]
  refine (hModel (srR₀ X p) d.q d.num N d.β (weightBound (srR₀ X p))
    hR hd.1 hd.2.2.1 hN (ps_model_weights_of _ hR).1 hβ).trans ?_
  calc
    _ ≤ C * (3 * L X ^ 2) * (3 * L X * Real.sqrt (x X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_weight_le hX1 p) hC.le) hbracket
        (by have := Real.log_natCast_nonneg d.q; positivity) (by positivity)
    _ = _ := by ring

private lemma log_powers' {X : ℕ} (hX : 1 ≤ X) : L X ≤ L X ^ 3 ∧ L X ^ 2 ≤ L X ^ 3 := by
  have hL := one_le_L hX
  exact ⟨by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 3),
    pow_le_pow_right₀ hL (by decide : 2 ≤ 3)⟩

private lemma geometric_sum_le_N {X N : ℕ} (hN : N ≤ Y X) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖expSum (fun _ => 1) N β‖ ≤ 4 * x X / (1 + x X * |β|) := by
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hphase (n : ℕ) : e ((n : ℝ) * β) = e β ^ n := by rw [mul_comm, Fourier.e_mul_nat]
  have hprod : ‖expSum (fun _ => 1) N β‖ * ‖e β - 1‖ ≤ 2 := by
    simpa only [expSum, one_mul, hphase] using
      ModelMajor.norm_geom_mul_le (e β) (Exc.norm_e β) N
  have hsin : 4 * |β| ≤ ‖e β - 1‖ := by
    rw [ModelMajor.norm_e_sub_one]
    linarith only [ModelMajor.two_abs_le_abs_sin_pi β hβ]
  have hweighted := (mul_le_mul_of_nonneg_left hsin (norm_nonneg _)).trans hprod
  have hNY : (N : ℝ) ≤ 2 * x X := by rw [← cast_Y']; exact_mod_cast hN
  have hlength := (Exc.norm_expSum_one_le N β).trans hNY
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hlength, mul_le_mul_of_nonneg_left hweighted hx, hx]

private lemma rowScale_le_log' {X d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ x X) :
    Progression.rowScale d ≤ 3 * L X := by
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  exact (Progression.rowScale_le d hd).trans
    (mul_le_mul_of_nonneg_left (one_add_log_le_L hd (hdX.trans (by linarith only [hx])))
      (by norm_num))

private lemma truncN_le {X N : ℕ} {p : SRParams} {α : ℝ} {d : ArcData}
    (hX : 1 ≤ X) (hd : Arc (Q X) α d) (hN : N ≤ Y X) :
    ‖truncN X p d N‖ ≤ 12 * L X * (x X / B X d) := by
  have hq : (0 : ℝ) < d.q := Nat.cast_pos.mpr hd.1
  have hqX := (arc_denom_le_sqrt' hd).trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX)))
  have hmu : ‖muOverPhi d.q‖ ≤ 3 * L X / (d.q : ℝ) := by
    refine (Exc.norm_muOverPhi_le d.q).trans ?_
    calc
      _ = Progression.rowScale d.q / (d.q : ℝ) := by
        rw [Progression.rowScale, div_right_comm, div_self hq.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (rowScale_le_log' hd.1 hqX) hq.le
  unfold truncN
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L hX)
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hB := hq.trans_le (denom_le_level X d)
  split_ifs with h
  · rw [norm_mul]
    calc
      _ ≤ (3 * L X / (d.q : ℝ)) * (4 * x X / (1 + x X * |d.β|)) :=
        mul_le_mul hmu (geometric_sum_le_N hN (arc_beta_half' hd)) (norm_nonneg _) (by positivity)
      _ = _ := by
        unfold B
        have hβpos : 0 < 1 + x X * |d.β| := by positivity
        field_simp [hq.ne', hβpos.ne']
        ring
  · rw [zero_mul, norm_zero]
    positivity

/-- The stage-1 step envelope for every prefix length `1 ≤ N ≤ Y`. -/
lemma prefix_envelope (p : SRParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
    ∀ k ∈ grid (P X), srBmin X p ≤ B_k X k → ∀ d : ℕ, 1 ≤ d → d ≤ X →
    ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
    ‖expSum (unitDensity d) N (α_k X k) - expSum (model (srR₀ X p)) N (α_k X k)‖ ≤
      srEnvelope X p k := by
  have hDiv := sr_divisor_budget_of
  have hSecond := sr_second_arc_of
  obtain ⟨C, hC, hModel⟩ := model_arc_error_N
  obtain ⟨Xm, hXm, hModelAt⟩ := hModel p
  have hε := eps_pos p
  obtain ⟨Xd, _, hDivAt⟩ := hDiv (srEps p / 3) (by positivity)
  let K := 2 * C + 12 + 48
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨Xl, _, hBudget⟩ := ps_log_budget_of K (srEps p - srEps p / 3) 3 (by linarith)
  refine ⟨max 16 (max Xm (max Xd Xl)), by omega, ?_⟩
  intro X hX k _ _ d hd hdX N hN1 hNY
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hL := one_le_L hX1
  let arc := (chosenArc X k).val
  have harc : Arc (Q X) (α_k X k) arc := (chosenArc X k).property (by omega)
  obtain ⟨hBlo, hBhi, arc', harc', hlo, hhi, hβ⟩ := hSecond X (α_k X k) arc (by omega) harc
  have hB : 0 < B_k X k := zero_lt_one.trans_le hBlo
  have hBhi' : B_k X k ≤ 2 * Real.sqrt (x X) := hBhi
  have hsqrt : Real.sqrt (x X) ≤ 2 * (x X / B_k X k) := by
    rw [← mul_div_assoc, le_div_iff₀ hB]
    calc
      _ ≤ Real.sqrt (x X) * (2 * Real.sqrt (x X)) :=
        mul_le_mul_of_nonneg_left hBhi' (Real.sqrt_nonneg _)
      _ = _ := by nlinarith only [Real.sq_sqrt hx.le]
  have hmodel : ‖expSum (model (srR₀ X p)) N (α_k X k)‖ ≤
      (2 * C + 12) * L X ^ 3 * (x X / B_k X k) := by
    let z := expSum (model (srR₀ X p)) N (α_k X k)
    let M := truncN X p arc N
    change ‖z‖ ≤ _
    calc
      _ = ‖(z - M) + M‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - M‖ + ‖M‖ := norm_add_le _ _
      _ ≤ C * L X ^ 3 * (2 * (x X / B_k X k)) + 12 * L X ^ 3 * (x X / B_k X k) := by
        refine add_le_add ((hModelAt X (by omega) _ _ harc N hN1).trans ?_)
          ((truncN_le hX1 harc hNY (p := p)).trans ?_)
        · exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (log_powers' hX1).1 (by norm_num)) (by positivity)
      _ = _ := by ring
  have hden : max (arc'.q : ℝ) (2 * (N : ℝ) / arc'.q) ≤ 16 * (x X / B_k X k) := by
    have hNY' : (N : ℝ) ≤ Y X := by exact_mod_cast hNY
    apply max_le
    · rw [mul_div_assoc] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · calc
        _ ≤ 2 * (Y X : ℝ) / arc'.q := by gcongr
        _ ≤ 2 * (Y X : ℝ) / (B_k X k / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
        _ = _ := by rw [cast_Y', div_div_eq_mul_div, mul_div_assoc]; ring
  have hdivisors := hDivAt X (by omega) d hd (by omega)
  have hscale := rowScale_le_log' hd (Nat.cast_le.mpr hdX)
  have hunit : ‖expSum (unitDensity d) N (α_k X k)‖ ≤
      48 * L X ^ 3 * x X ^ (srEps p / 3) * (x X / B_k X k) := calc
    _ ≤ Progression.rowScale d * (d.divisors.card : ℝ) *
        max (arc'.q : ℝ) (2 * (N : ℝ) / arc'.q) :=
      PowerSavingRankRange.unit_expSum_le ps_interval_geom_of hd N arc' harc' hβ
    _ ≤ (3 * L X ^ 3 * x X ^ (srEps p / 3)) * (16 * (x X / B_k X k)) := by
      have hscale' := hscale.trans (mul_le_mul_of_nonneg_left (log_powers' hX1).1 (by norm_num))
      exact mul_le_mul (mul_le_mul hscale' hdivisors (Nat.cast_nonneg _) (by positivity)) hden
        ((Nat.cast_nonneg arc'.q).trans (le_max_left _ _)) (by positivity)
    _ = _ := by ring
  have hmodel' : ‖expSum (model (srR₀ X p)) N (α_k X k)‖ ≤
      (2 * C + 12) * L X ^ 3 * x X ^ (srEps p / 3) * (x X / B_k X k) := by
    have hpow := Real.one_le_rpow (one_le_x hX1) (show 0 ≤ srEps p / 3 by positivity)
    exact hmodel.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hpow) (by positivity))
  have hbudget : K * L X ^ 3 ≤ x X ^ (srEps p - srEps p / 3) := by
    simpa only [abs_of_pos hK] using hBudget X (by omega)
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hunit hmodel'
    _ = (K * L X ^ 3) * x X ^ (srEps p / 3) * (x X / B_k X k) := by dsimp only [K]; ring
    _ ≤ (x X ^ (srEps p - srEps p / 3)) * x X ^ (srEps p / 3) * (x X / B_k X k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (by positivity)) (by positivity)
    _ = _ := by rw [srEnvelope, ← Real.rpow_add hx, sub_add_cancel]

/-- Summation by parts on `range M`. -/
lemma abel_range (b : ℕ → ℂ) (a : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ range M, b (n + 1) * a (n + 1) =
      b M * (∑ k ∈ range M, a (k + 1)) -
        ∑ n ∈ range M, (b (n + 1) - b n) * (∑ k ∈ range n, a (k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => (b (n + 1) - b n) * _),
      Finset.sum_range_succ (fun k => a (k + 1))]
    ring

lemma sum_Icc_one_eq' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ m ∈ range N, f (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun m => f (m + 1)) N).symm

end DsA1

open DsA1

/-- PLAN Lemma W2: one envelope `x^{2ε} x/B` for every step on the upper arcs. -/
theorem ds_R_envelope_of : ds_R_envelope := by
  intro τ hτ p
  obtain ⟨Cρ, hCρ, hρ⟩ := ds_rho_regular_of
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
  obtain ⟨Xe, hXe, hEnv⟩ := prefix_envelope p.primeSide
  have hε := eps_pos p.primeSide
  obtain ⟨Xb, -, hBudget⟩ := ps_log_budget_of (2 * Cρ) (srEps p.primeSide) 0 hε
  refine ⟨max Xe (max Xρ Xb), hXe.trans (le_max_left _ _), fun X hX k hk hB d hd hdX => ?_⟩
  have hXe' : Xe ≤ X := (le_max_left _ _).trans hX
  have hXρ' : Xρ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXb' : Xb ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  obtain ⟨hρn, hρv⟩ := hρX X hXρ'
  set α := α_k X k
  set ρ : ℕ → ℂ := fun n => ((dsRho τ X n : ℝ) : ℂ) with hρdef
  set a : ℕ → ℂ := fun n => (unitDensity d n - model (srR₀ X p.primeSide) n) * e (n * α)
    with hadef
  set E := srEnvelope X p.primeSide k
  have hBpos : 0 < B_k X k := (Real.rpow_pos_of_pos hx _).trans_le hB
  have hE0 : 0 ≤ E := by unfold E srEnvelope; positivity
  -- the difference is a profile-weighted sum
  have hdiff : dsRWhole τ X p α - dsRStep τ X d α = ∑ n ∈ Icc 1 (Y X), ρ n * a n := by
    simp only [dsRWhole, dsRStep, dsFR, dsStepR, expSum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [dsfR, hn, if_true, hρdef, hadef, model]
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
      exact hEnv X hXe' k hk hB d hd hdX n hpos hn
  have hρY : ρ (Y X) = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : dsRho τ X (Y X) ≠ 0 := fun h0 => h (by rw [h0]; simp)
    have := ((hρn (Y X)).2.2 h').2
    unfold Y at this
    omega
  have hρ0 : ρ 0 = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : dsRho τ X 0 ≠ 0 := fun h0 => h (by rw [h0]; simp)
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
        ∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n| := by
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
  have hbudget : 2 * Cρ ≤ x X ^ srEps p.primeSide := by
    simpa [abs_of_pos hCρ] using hBudget X hXb'
  rw [hdiff, hsum, norm_neg]
  calc ‖∑ n ∈ range (Y X), (ρ (n + 1) - ρ n) * ∑ j ∈ range n, a (j + 1)‖ ≤
        ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ * E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA n (mem_range.mp hn).le) (norm_nonneg _)
    _ = (∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖) * E := by rw [sum_mul]
    _ ≤ (2 * Cρ) * E := mul_le_mul_of_nonneg_right hvar hE0
    _ ≤ x X ^ srEps p.primeSide * E := mul_le_mul_of_nonneg_right hbudget hE0
    _ = x X ^ (2 * srEps p.primeSide) * (x X / B_k X k) := by
        unfold E srEnvelope
        rw [← mul_assoc, ← Real.rpow_add hx, two_mul]

end

end Goldbach
