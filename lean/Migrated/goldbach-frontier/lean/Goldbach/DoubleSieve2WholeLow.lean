import Goldbach.DoubleSieve2WholeWindow
import Goldbach.DoubleSieve2WholePrime
import Goldbach.DoubleSieve2ProfileEnv
import Goldbach.DoubleSieveWholeArc
import Goldbach.DoubleSieveWholeLow

/-! # Double sieve 2 · A2w: the low arcs of the overshoot weight (Lemma W4)

`ds2_R_low`: the square mass of `F_R` on the grid points with `B_k < B_min = x^{1/60}` is at most
`x^{1 - 1/200}`. This is `DoubleSieveWholeLow` with `DSParams → DS2Params`, `dsR* → ds2R*`; the generic
pieces of that file are imported unchanged: `DsA2.low_arc_witness` (a grid point below the level is a witness
for the step equal to its own denominator), `DsA2.sum_le_sum_cover`, `DsA2.low_numeric` (the exponents
`1/10 + 1/60 + 7/8 = 119/120 < 199/200`), and the pointwise comparison `DsA2.prefix_arc_le` of the prefix
sums of the unit density of `q` and of the model on the arc of `q` (`DoubleSieveWholeArc`).

Let `k` be a low-arc grid point with chosen arc `(q, a, β)`: `q ≤ B_k < B_min`, `q x |β| < B_min`, hence
`torusDist (q α_k) ≤ B_min / x =: w`, so `k` is a witness for the step `q`. Write `F_R = St_q + Δ` with
`Δ = ∑ ρ(n) (unitDensity q n - model R₀ n) e(nα)`: by Abel summation against the profile
(`profile_diff_le`, uses `ds2_rho_regular`) and the prefix comparison, `|Δ| ≤ D₀ L³ x^{1/20}`; the mass of `St_q`
on the witness set is `≤ C x L^K (w + x^{-1/8})` by the step-window bound `ds2_R_window` applied to `Z = St_q`,
and there are at most `⌊B_min⌋` steps.

`ds2_R_low_of (hV : ds2_step_window) (hReg : ds2_rho_regular) : ds2_R_low`, also in the two stages
`ds2_R_low_of_window (hW : ds2_R_window)` and the robust form `ds2_R_low_of_eventual` (hypothesis
`ds2StepWindowLow`: the part of the step variance the low arcs use). -/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

namespace DoubleSieve2Whole

/-- For `X ≥ 4`: `0 < B_min`, the width `B_min / x` is at most `1/2`, and a step `d ≤ B_min` is at most `X`
with `max (B_min/x) (d/x) = B_min/x`. -/
lemma bmin_facts (p : DS2Params) {X : ℕ} (hX : 4 ≤ X) :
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
lemma low_core {τ : DSTable} (hτ : ds2TableOK τ) (hReg : ds2_rho_regular) (p : DS2Params)
    {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hwin : sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ srBmin X p.primeSide →
      gridMean (P X) (srWitness X (grid (P X)) d (srBmin X p.primeSide / x X))
          (ds2RStep τ X d) ≤
        C * x X * L X ^ K * (srBmin X p.primeSide / x X + x X ^ (-(1 / 8 : ℝ)))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ds2Targets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (ds2RWhole τ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xw, hXw, hwinX⟩ := hwin
  obtain ⟨Cρ, hCρ, hρ⟩ := hReg
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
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
      ‖ds2RWhole τ X p (α_k X k)‖ ^ 2 ≤
        2 * ‖ds2RStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2 := by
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
    have hdiff := profile_diff_le p hρn hρv hX1 (qk k) (α_k X k)
      (by positivity : 0 ≤ (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ)) hE
    have hD' : ‖ds2RWhole τ X p (α_k X k) - ds2RStep τ X (qk k) (α_k X k)‖ ≤ D := by
      refine hdiff.trans_eq ?_
      rw [hD, hD₀]
      ring
    have htri : ‖ds2RWhole τ X p (α_k X k)‖ ≤ ‖ds2RStep τ X (qk k) (α_k X k)‖ + D := by
      calc ‖ds2RWhole τ X p (α_k X k)‖
          = ‖ds2RStep τ X (qk k) (α_k X k) +
              (ds2RWhole τ X p (α_k X k) - ds2RStep τ X (qk k) (α_k X k))‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hD' _)
    refine ⟨mem_Icc.mpr ⟨hq1, hqM⟩, mem_filter.mpr ⟨hkg, htorus⟩, ?_⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖ds2RStep τ X (qk k) (α_k X k)‖ - D)]
  -- summation over the low arcs
  have hsum : ∑ k ∈ low, ‖ds2RWhole τ X p (α_k X k)‖ ^ 2 ≤
      2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
          ‖ds2RStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
    calc ∑ k ∈ low, ‖ds2RWhole τ X p (α_k X k)‖ ^ 2
        ≤ ∑ k ∈ low, (2 * ‖ds2RStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2) :=
          sum_le_sum fun k hk => (hpoint k hk).2.2
      _ = 2 * ∑ k ∈ low, ‖ds2RStep τ X (qk k) (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hcover := DsA2.sum_le_sum_cover low (Icc 1 M) (fun q => srWitness X (grid (P X)) q w)
            qk (fun q k => ‖ds2RStep τ X q (α_k X k)‖ ^ 2) (fun _ _ => sq_nonneg _)
            (fun k hk => ⟨(hpoint k hk).1, (hpoint k hk).2.1⟩)
          linarith only [hcover]
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hcard : (low.card : ℝ) ≤ (P X : ℝ) := by
    have h := card_le_card (filter_subset (fun k => ¬ Bm ≤ B_k X k) (grid (P X)))
    rw [grid, card_range] at h
    exact_mod_cast h
  have hwinq : ∀ q ∈ Icc 1 M,
      (∑ k ∈ srWitness X (grid (P X)) q w, ‖ds2RStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) ≤
        C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
    have hqB : (q : ℝ) ≤ Bm := (Nat.cast_le.mpr hqM).trans (Nat.floor_le hBm0.le)
    exact hwinX X hxw q hq1 hqB
  have hmean : gridMean (P X) low (ds2RWhole τ X p) ≤
      2 * ((M : ℝ) * (C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))))) + 2 * D ^ 2 := by
    have h1 : gridMean (P X) low (ds2RWhole τ X p) =
        (∑ k ∈ low, ‖ds2RWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ) := rfl
    rw [h1]
    calc (∑ k ∈ low, ‖ds2RWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ)
        ≤ (2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
            ‖ds2RStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2)) / (P X : ℝ) :=
          div_le_div_of_nonneg_right hsum hP.le
      _ = 2 * ∑ q ∈ Icc 1 M, (∑ k ∈ srWitness X (grid (P X)) q w,
            ‖ds2RStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) +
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
  calc gridMean (P X) ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) (ds2RWhole τ X p)
      ≤ gridMean (P X) low (ds2RWhole τ X p) := Rows.gridMean_mono (P X) hsub _
    _ ≤ _ := hmean
    _ ≤ _ := DsA2.low_numeric hx1 hL0 hC hBm (Nat.floor_le hBm0.le) hBa' hBb'

end DoubleSieve2Whole

open DoubleSieve2Whole

/-- Lemma W4 from the step-window mass bound `ds2_R_window` and the regularity of the profile. -/
theorem ds2_R_low_of_window (hW : ds2_R_window) (hReg : ds2_rho_regular) : ds2_R_low := by
  intro H τ hτ p
  obtain ⟨C, K, hC, hwin⟩ := hW H τ hτ
  refine low_core (K := K) hτ hReg p hC ⟨4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hw0, hw2, hsteps⟩ := bmin_facts p hX
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have h := hwin X d (by omega) hd hdX (srBmin X p.primeSide / x X) (grid (P X))
    (ds2RStep τ X d) hw0 hw2 (subset_refl _)
    (fun k _ => by linarith only [norm_nonneg (ds2RStep τ X d (α_k X k))])
  rwa [hmax] at h

/-- Lemma W4: the low arcs of the overshoot weight, from the restricted step variance and the regularity of
the profile of `R = R₂ + R₅`. -/
theorem ds2_R_low_of (hV : ds2_step_window) (hReg : ds2_rho_regular) : ds2_R_low :=
  ds2_R_low_of_window (ds2_R_window_of hV) hReg

/-- What the low arcs use of the restricted step variance `ds2_step_window`: large `X`, the steps
`1 ≤ d ≤ x^{1/60}` and the single length `rankWindowLength X d (x^{1/60}/x)` (about `x^{59/60}/8`). The
constants and the threshold may depend on the table and on the parameters. -/
def ds2StepWindowLow (τ : DSTable) (p : DS2Params) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d →
    (d : ℝ) ≤ srBmin X p.primeSide →
    gridMean (P X) (grid (P X)) (fun α => ds2StepR τ X d α *
        negativeBlock (rankWindowLength X d (srBmin X p.primeSide / x X)) ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * ((rankWindowLength X d (srBmin X p.primeSide / x X) : ℕ) +
        ((rankWindowLength X d (srBmin X p.primeSide / x X) : ℕ) : ℝ) ^ 2 /
          (sr2Z X ds2Theta : ℝ))

/-- `ds2_step_window` contains `ds2StepWindowLow` for every table and parameter record. -/
theorem ds2StepWindowLow_of (hV : ds2_step_window) (H : DirichletLZerosOnLine) (τ : DSTable)
    (hτ : ds2TableOK τ) (p : DS2Params) : ds2StepWindowLow τ p := by
  obtain ⟨C, K, hC, hstep⟩ := hV H
  refine ⟨C, K, hC, 4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hdX, -⟩ := (bmin_facts p hX).2.2 d hdB
  obtain ⟨hlen, hspan, -, -⟩ := PowerSavingRankRange.rankWindowLength_bounds
    (show 0 < X by omega) hd hdX (srBmin X p.primeSide / x X)
  exact hstep τ hτ X d _ (by omega) hd hlen hspan

/-- Lemma W4 from the restricted step variance in the range where it is used (`ds2StepWindowLow`): robust
form of `ds2_R_low_of`. -/
theorem ds2_R_low_of_eventual (hReg : ds2_rho_regular)
    (h : DirichletLZerosOnLine → ∀ τ : DSTable, ds2TableOK τ → ∀ p : DS2Params,
      ds2StepWindowLow τ p) : ds2_R_low := by
  intro H τ hτ p
  obtain ⟨C, K, hC, X₀, hX₀, hstep⟩ := h H τ hτ p
  refine low_core (K := K) hτ hReg p (by positivity : (0 : ℝ) < 256 * C)
    ⟨max X₀ 4, hX₀.trans (le_max_left _ _), fun X hX d hd hdB => ?_⟩
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨-, -, hsteps⟩ := bmin_facts p hX4
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have hw := window_mass_at (Z := ds2StepR τ X d) hC (show 3 ≤ X by omega) hd hdX
    (subset_refl (grid (P X)))
    (fun k _ => by linarith only [norm_nonneg (ds2StepR τ X d (α_k X k))])
    (hstep X ((le_max_left _ _).trans hX) d hd hdB)
  rw [hmax] at hw
  exact hw

end

end Goldbach
