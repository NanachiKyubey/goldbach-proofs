import Goldbach.DoubleSieveWholeWindow
import Goldbach.DoubleSieveWholeArc
import Goldbach.DoubleSieveProfileEnvelope
import Goldbach.DoubleSieveProfilePrime

/-! # Double sieve · A2: the low arcs of the overshoot weight (PLAN Lemma W4)

`ds_R_low`: the square mass of `F_R` on the grid points with `B_k < B_min = x^{1/60}` is at most
`x^{1 - 1/200}`.

Proof. Let `k` be such a point, with chosen arc `(q, a, β)`. Then `q ≤ B_k < B_min` and
`q x |β| < B_min`, so `torusDist (q α_k) ≤ B_min / x =: w`: the point is a witness for the step
`q`, its own denominator (`low_arc_witness`). Write `F_R = St_q + Δ` with
`Δ = ∑ ρ(n) (unitDensity q n - model R₀ n) e(nα)`.

* `|Δ| ≤ 2 Cρ (7 q³ + C L³ R₀)` by Abel summation against the profile (`profile_diff_le`, the
  argument of `ds_R_envelope_of`) and the prefix comparison `prefix_arc_le` on the arc of `q`
  (`q ≤ R₀ = ⌊x^{1/30}⌋`). So `|Δ| ≤ D₀ L³ x^{1/20}`.
* The points with a given `q` lie in `srWitness X grid q w`; on it the mass of `St_q` is
  `≤ C x L^K (w + x^{-1/8})` (the step-window bound `ds_R_window`, applied to `Z = St_q`).
  There are at most `⌊B_min⌋` values of `q` (`sum_le_sum_cover`).

Total: `2 ⌊B_min⌋ C x L^K (B_min/x + x^{-1/8}) + 2 D₀² L⁶ x^{1/10} ≤ x^{1 - 1/200}`
(`low_numeric`: `1/10 + 1/60 + 7/8 = 119/120 < 199/200`).

`low_core` states exactly what is used of the step-window bound: large `X`, steps
`1 ≤ d ≤ x^{1/60}`, the width `x^{1/60}/x`, the full grid and `Z = St_d`.

Theorems: `ds_R_low_of_window : ds_R_window → ds_R_low`, `ds_R_low_of : ds_step_window → ds_R_low`
and the robust form `ds_R_low_of_eventual`, which takes the restricted step variance only where
the low arcs use it (`dsStepWindowLow`: eventually in `X`, steps `d ≤ x^{1/60}`, the single length
`rankWindowLength X d (x^{1/60}/x)`, constants and threshold depending on the table and on the
parameters); `dsStepWindowLow_of` derives it from the frozen `ds_step_window`. -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace DsA2

open DsA1

/-- Abel summation against the profile: a bound for the prefix sums of
`unitDensity d - model R₀` at `α`, uniform in the prefix length, bounds `F_R(α) - St_d(α)`. -/
lemma profile_diff_le {τ : DSTable} {X : ℕ} (p : DSParams) {Cρ : ℝ}
    (hρn : ∀ n : ℕ, 0 ≤ dsRho τ X n ∧ dsRho τ X n ≤ Cρ ∧ (dsRho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X))
    (hρv : (∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n|) ≤ Cρ)
    (hX : 1 ≤ X) (d : ℕ) (α : ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hpre : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
      ‖expSum (unitDensity d) N α - expSum (model (srR₀ X p.primeSide)) N α‖ ≤ E) :
    ‖dsRWhole τ X p α - dsRStep τ X d α‖ ≤ 2 * Cρ * E := by
  set ρ : ℕ → ℂ := fun n => ((dsRho τ X n : ℝ) : ℂ) with hρdef
  set a : ℕ → ℂ := fun n => (unitDensity d n - model (srR₀ X p.primeSide) n) * e (n * α)
    with hadef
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
      exact hpre n hpos hn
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
  rw [hdiff, hsum, norm_neg]
  calc ‖∑ n ∈ range (Y X), (ρ (n + 1) - ρ n) * ∑ j ∈ range n, a (j + 1)‖ ≤
        ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ * E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA n (mem_range.mp hn).le) (norm_nonneg _)
    _ = (∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖) * E := by rw [sum_mul]
    _ ≤ (2 * Cρ) * E := mul_le_mul_of_nonneg_right hvar hE0

/-- A grid point below the level `Bm` is a witness for the step equal to the denominator of its
own chosen arc, with width `Bm / x`. -/
lemma low_arc_witness {X k : ℕ} (hX : 3 ≤ X) {Bm : ℝ} (hlow : ¬ Bm ≤ B_k X k) :
    1 ≤ (chosenArc X k).val.q ∧ ((chosenArc X k).val.q : ℝ) < Bm ∧
      torusDist (((chosenArc X k).val.q : ℝ) * α_k X k) ≤ Bm / x X := by
  have harc : Arc (Q X) (α_k X k) (chosenArc X k).val := (chosenArc X k).property hX
  set d := (chosenArc X k).val with hd
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℝ) < (d.q : ℝ) := Nat.cast_pos.mpr harc.1
  have hB : B X d < Bm := lt_of_not_ge hlow
  refine ⟨harc.1, (denom_le_level X d).trans_lt hB, ?_⟩
  let n : ℤ := (d.num : ℤ) + (d.q : ℤ) * d.shift
  have hsplit : (d.q : ℝ) * α_k X k - (n : ℝ) = (d.q : ℝ) * d.β := by
    rw [harc.2.2.2.2]
    simp only [n]
    push_cast
    field_simp
    ring
  have hBexp : B X d = (d.q : ℝ) + (d.q : ℝ) * |d.β| * x X := by unfold B; ring
  calc torusDist ((d.q : ℝ) * α_k X k)
      ≤ |(d.q : ℝ) * α_k X k - (n : ℝ)| := round_le _ _
    _ = (d.q : ℝ) * |d.β| := by rw [hsplit, abs_mul, abs_of_pos hq0]
    _ ≤ Bm / x X := by
        rw [le_div_iff₀ hx]
        linarith only [hB, hBexp, hq0]

/-- A sum over points, each charged to one of the sets containing it. -/
lemma sum_le_sum_cover (low S : Finset ℕ) (Wt : ℕ → Finset ℕ) (qk : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ q k, 0 ≤ f q k) (hmem : ∀ k ∈ low, qk k ∈ S ∧ k ∈ Wt (qk k)) :
    ∑ k ∈ low, f (qk k) k ≤ ∑ q ∈ S, ∑ k ∈ Wt q, f q k := by
  calc ∑ k ∈ low, f (qk k) k
      ≤ ∑ k ∈ low, ∑ q ∈ S, if k ∈ Wt q then f q k else 0 := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨h1, h2⟩ := hmem k hk
        have h := single_le_sum (f := fun q => if k ∈ Wt q then f q k else 0)
          (fun q _ => by split_ifs <;> [exact hf q k; exact le_rfl]) h1
        simpa only [h2, if_true] using h
    _ = ∑ q ∈ S, ∑ k ∈ low, if k ∈ Wt q then f q k else 0 := sum_comm
    _ ≤ ∑ q ∈ S, ∑ k ∈ Wt q, f q k := by
        refine sum_le_sum fun q _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.mp hk).2)
          (fun k _ _ => hf q k)

/-- The numerical closing of the low arcs: `1/10 + 1/60 + 7/8 = 119/120 < 199/200` and
`1/2 + 1/10 < 199/200`. -/
lemma low_numeric {xx Lx C D₀ Bm Mr : ℝ} {K : ℕ} (hx1 : 1 ≤ xx) (hL : 0 ≤ Lx) (hC : 0 < C)
    (hBm : Bm = xx ^ (1 / 60 : ℝ)) (hM : Mr ≤ Bm)
    (hBa : 8 * C * Lx ^ K ≤ xx ^ (1 / 10 : ℝ)) (hBb : 4 * D₀ ^ 2 * Lx ^ 6 ≤ xx ^ (1 / 2 : ℝ)) :
    2 * (Mr * (C * xx * Lx ^ K * (Bm / xx + xx ^ (-(1 / 8 : ℝ))))) +
      2 * (D₀ * Lx ^ 3 * xx ^ (1 / 20 : ℝ)) ^ 2 ≤ xx ^ (1 - (1 / 200 : ℝ)) := by
  have hx : 0 < xx := zero_lt_one.trans_le hx1
  have hLK : 0 ≤ Lx ^ K := pow_nonneg hL K
  have h60 : 0 < xx ^ (1 / 60 : ℝ) := Real.rpow_pos_of_pos hx _
  have h78 : 0 < xx ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hx _
  have h10 : 0 < xx ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx _
  have hBm0 : 0 < Bm := hBm ▸ h60
  -- `x (Bm/x + x^{-1/8}) = Bm + x^{7/8}`
  have e1 : xx * (Bm / xx + xx ^ (-(1 / 8 : ℝ))) = Bm + xx ^ (7 / 8 : ℝ) := by
    have h : xx ^ (7 / 8 : ℝ) = xx * xx ^ (-(1 / 8 : ℝ)) := by
      have h' : xx ^ ((1 : ℝ) + -(1 / 8 : ℝ)) = xx ^ (1 : ℝ) * xx ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_add hx _ _
      rw [Real.rpow_one] at h'
      rw [← h']
      norm_num
    rw [mul_add, mul_div_cancel₀ _ hx.ne', h]
  have e2 : Bm ≤ xx ^ (7 / 8 : ℝ) :=
    hBm ▸ Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hp1 : xx ^ (1 / 10 : ℝ) * (xx ^ (1 / 60 : ℝ) * xx ^ (7 / 8 : ℝ)) =
      xx ^ (119 / 120 : ℝ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  have hp2 : xx ^ (119 / 120 : ℝ) ≤ xx ^ (1 - (1 / 200 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hp3 : (xx ^ (1 / 20 : ℝ)) ^ 2 = xx ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hp4 : xx ^ (1 / 2 : ℝ) * xx ^ (1 / 10 : ℝ) ≤ xx ^ (1 - (1 / 200 : ℝ)) := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  -- first term
  have hfirst : 2 * (Mr * (C * xx * Lx ^ K * (Bm / xx + xx ^ (-(1 / 8 : ℝ))))) ≤
      xx ^ (1 - (1 / 200 : ℝ)) / 2 := by
    calc 2 * (Mr * (C * xx * Lx ^ K * (Bm / xx + xx ^ (-(1 / 8 : ℝ)))))
        = 2 * Mr * (C * Lx ^ K) * (xx * (Bm / xx + xx ^ (-(1 / 8 : ℝ)))) := by ring
      _ = 2 * Mr * (C * Lx ^ K) * (Bm + xx ^ (7 / 8 : ℝ)) := by rw [e1]
      _ ≤ 2 * Bm * (C * Lx ^ K) * (xx ^ (7 / 8 : ℝ) + xx ^ (7 / 8 : ℝ)) := by
          have hCL : 0 ≤ C * Lx ^ K := mul_nonneg hC.le hLK
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM (by norm_num)) hCL) (by linarith only [e2])
            (by linarith only [hBm0, h78]) (by positivity)
      _ = (8 * C * Lx ^ K) * (xx ^ (1 / 60 : ℝ) * xx ^ (7 / 8 : ℝ)) / 2 := by rw [hBm]; ring
      _ ≤ xx ^ (1 / 10 : ℝ) * (xx ^ (1 / 60 : ℝ) * xx ^ (7 / 8 : ℝ)) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBa (mul_nonneg h60.le h78.le)) (by norm_num)
      _ ≤ xx ^ (1 - (1 / 200 : ℝ)) / 2 := by
          rw [hp1]
          exact div_le_div_of_nonneg_right hp2 (by norm_num)
  have hsecond : 2 * (D₀ * Lx ^ 3 * xx ^ (1 / 20 : ℝ)) ^ 2 ≤ xx ^ (1 - (1 / 200 : ℝ)) / 2 := by
    calc 2 * (D₀ * Lx ^ 3 * xx ^ (1 / 20 : ℝ)) ^ 2
        = (4 * D₀ ^ 2 * Lx ^ 6) * (xx ^ (1 / 20 : ℝ)) ^ 2 / 2 := by ring
      _ = (4 * D₀ ^ 2 * Lx ^ 6) * xx ^ (1 / 10 : ℝ) / 2 := by rw [hp3]
      _ ≤ xx ^ (1 / 2 : ℝ) * xx ^ (1 / 10 : ℝ) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBb h10.le) (by norm_num)
      _ ≤ xx ^ (1 - (1 / 200 : ℝ)) / 2 := div_le_div_of_nonneg_right hp4 (by norm_num)
  linarith only [hfirst, hsecond]

/-- PLAN Lemma W4 from the step-window bound in the range where it is used: large `X`, steps
`1 ≤ d ≤ B_min = x^{1/60}`, width `B_min / x`, the full grid and `Z = St_d`. -/
lemma low_core {τ : DSTable} (hτ : dsTableOK τ) (p : DSParams) {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hwin : sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ srBmin X p.primeSide →
      gridMean (P X) (srWitness X (grid (P X)) d (srBmin X p.primeSide / x X))
          (dsRStep τ X d) ≤
        C * x X * L X ^ K * (srBmin X p.primeSide / x X + x X ^ (-(1 / 8 : ℝ)))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (dsRWhole τ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xw, hXw, hwinX⟩ := hwin
  obtain ⟨Cρ, hCρ, hρ⟩ := ds_rho_regular_of
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
  obtain ⟨Cm, hCm, hpre⟩ := prefix_arc_le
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
      ‖dsRWhole τ X p (α_k X k)‖ ^ 2 ≤
        2 * ‖dsRStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2 := by
    intro k hk
    obtain ⟨hkg, hklow⟩ := mem_filter.mp hk
    obtain ⟨hq1, hqlt, htorus⟩ := low_arc_witness hX3 hklow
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
    have hdiff := profile_diff_le p hρn hρv hX1 (qk k) (α_k X k)
      (by positivity : 0 ≤ (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ)) hE
    have hD' : ‖dsRWhole τ X p (α_k X k) - dsRStep τ X (qk k) (α_k X k)‖ ≤ D := by
      refine hdiff.trans_eq ?_
      rw [hD, hD₀]
      ring
    have htri : ‖dsRWhole τ X p (α_k X k)‖ ≤ ‖dsRStep τ X (qk k) (α_k X k)‖ + D := by
      calc ‖dsRWhole τ X p (α_k X k)‖
          = ‖dsRStep τ X (qk k) (α_k X k) +
              (dsRWhole τ X p (α_k X k) - dsRStep τ X (qk k) (α_k X k))‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hD' _)
    refine ⟨mem_Icc.mpr ⟨hq1, hqM⟩, mem_filter.mpr ⟨hkg, htorus⟩, ?_⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖dsRStep τ X (qk k) (α_k X k)‖ - D)]
  -- summation over the low arcs
  have hsum : ∑ k ∈ low, ‖dsRWhole τ X p (α_k X k)‖ ^ 2 ≤
      2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
          ‖dsRStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
    calc ∑ k ∈ low, ‖dsRWhole τ X p (α_k X k)‖ ^ 2
        ≤ ∑ k ∈ low, (2 * ‖dsRStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2) :=
          sum_le_sum fun k hk => (hpoint k hk).2.2
      _ = 2 * ∑ k ∈ low, ‖dsRStep τ X (qk k) (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hcover := sum_le_sum_cover low (Icc 1 M) (fun q => srWitness X (grid (P X)) q w) qk
            (fun q k => ‖dsRStep τ X q (α_k X k)‖ ^ 2) (fun _ _ => sq_nonneg _)
            (fun k hk => ⟨(hpoint k hk).1, (hpoint k hk).2.1⟩)
          linarith only [hcover]
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hcard : (low.card : ℝ) ≤ (P X : ℝ) := by
    have h := card_le_card (filter_subset (fun k => ¬ Bm ≤ B_k X k) (grid (P X)))
    rw [grid, card_range] at h
    exact_mod_cast h
  have hwinq : ∀ q ∈ Icc 1 M,
      (∑ k ∈ srWitness X (grid (P X)) q w, ‖dsRStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) ≤
        C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
    have hqB : (q : ℝ) ≤ Bm := (Nat.cast_le.mpr hqM).trans (Nat.floor_le hBm0.le)
    exact hwinX X hxw q hq1 hqB
  have hmean : gridMean (P X) low (dsRWhole τ X p) ≤
      2 * ((M : ℝ) * (C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))))) + 2 * D ^ 2 := by
    have h1 : gridMean (P X) low (dsRWhole τ X p) =
        (∑ k ∈ low, ‖dsRWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ) := rfl
    rw [h1]
    calc (∑ k ∈ low, ‖dsRWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ)
        ≤ (2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
            ‖dsRStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2)) / (P X : ℝ) :=
          div_le_div_of_nonneg_right hsum hP.le
      _ = 2 * ∑ q ∈ Icc 1 M, (∑ k ∈ srWitness X (grid (P X)) q w,
            ‖dsRStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) +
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
  calc gridMean (P X) ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) (dsRWhole τ X p)
      ≤ gridMean (P X) low (dsRWhole τ X p) := Rows.gridMean_mono (P X) hsub _
    _ ≤ _ := hmean
    _ ≤ _ := low_numeric hx1 hL0 hC hBm (Nat.floor_le hBm0.le) hBa' hBb'

/-- For `X ≥ 4`: `0 < B_min`, the width `B_min / x` is at most `1/2`, and a step `d ≤ B_min` is
at most `X` with `max (B_min/x) (d/x) = B_min/x`. -/
lemma bmin_facts (p : DSParams) {X : ℕ} (hX : 4 ≤ X) :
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

end DsA2

open DsA2

/-- PLAN Lemma W4 from the step-window mass bound `ds_R_window`. -/
theorem ds_R_low_of_window (hW : ds_R_window) : ds_R_low := by
  intro H τ hτ p
  obtain ⟨C, K, hC, hwin⟩ := hW H τ hτ
  refine low_core (K := K) hτ p hC ⟨4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hw0, hw2, hsteps⟩ := bmin_facts p hX
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have h := hwin X d (by omega) hd hdX (srBmin X p.primeSide / x X) (grid (P X))
    (dsRStep τ X d) hw0 hw2 (subset_refl _)
    (fun k _ => by linarith only [norm_nonneg (dsRStep τ X d (α_k X k))])
  rwa [hmax] at h

/-- PLAN Lemma W4: the low arcs of the overshoot weight, from the restricted step variance. -/
theorem ds_R_low_of (hV : ds_step_window) : ds_R_low :=
  ds_R_low_of_window (ds_R_window_of hV)

/-- What the low arcs use of the restricted step variance `ds_step_window`: large `X`, the steps
`1 ≤ d ≤ x^{1/60}` and the single length `rankWindowLength X d (x^{1/60}/x)` (about
`x^{59/60}/8`). The constants and the threshold may depend on the table and on the parameters. -/
def dsStepWindowLow (τ : DSTable) (p : DSParams) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d →
    (d : ℝ) ≤ srBmin X p.primeSide →
    gridMean (P X) (grid (P X)) (fun α => dsStepR τ X d α *
        negativeBlock (rankWindowLength X d (srBmin X p.primeSide / x X)) ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * ((rankWindowLength X d (srBmin X p.primeSide / x X) : ℕ) +
        ((rankWindowLength X d (srBmin X p.primeSide / x X) : ℕ) : ℝ) ^ 2 /
          (sr2Z X dsTheta : ℝ))

/-- `ds_step_window` contains `dsStepWindowLow` for every table and parameter record. -/
theorem dsStepWindowLow_of (hV : ds_step_window) (H : DirichletLZerosOnLine) (τ : DSTable)
    (hτ : dsTableOK τ) (p : DSParams) : dsStepWindowLow τ p := by
  obtain ⟨C, K, hC, hstep⟩ := hV H
  refine ⟨C, K, hC, 4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hdX, -⟩ := (bmin_facts p hX).2.2 d hdB
  obtain ⟨hlen, hspan, -, -⟩ := PowerSavingRankRange.rankWindowLength_bounds
    (show 0 < X by omega) hd hdX (srBmin X p.primeSide / x X)
  exact hstep τ hτ X d _ (by omega) hd hlen hspan

/-- PLAN Lemma W4 from the restricted step variance in the range where it is used
(`dsStepWindowLow`): robust form of `ds_R_low_of`. -/
theorem ds_R_low_of_eventual
    (h : DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → ∀ p : DSParams,
      dsStepWindowLow τ p) : ds_R_low := by
  intro H τ hτ p
  obtain ⟨C, K, hC, X₀, hX₀, hstep⟩ := h H τ hτ p
  refine low_core (K := K) hτ p (by positivity : (0 : ℝ) < 256 * C)
    ⟨max X₀ 4, hX₀.trans (le_max_left _ _), fun X hX d hd hdB => ?_⟩
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨-, -, hsteps⟩ := bmin_facts p hX4
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have hw := window_mass_at (Z := dsStepR τ X d) hC (show 3 ≤ X by omega) hd hdX
    (subset_refl (grid (P X)))
    (fun k _ => by linarith only [norm_nonneg (dsStepR τ X d (α_k X k))])
    (hstep X ((le_max_left _ _).trans hX) d hd hdB)
  rw [hmax] at hw
  exact hw

end

end Goldbach
