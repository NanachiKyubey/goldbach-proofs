import Goldbach.DoubleSieve6Range
import Goldbach.DoubleSieve5Variance
import Batteries.Tactic.OpenPrivate

/-! DS5 whole-factor analytic inputs at the generalized DS6 target size. -/

namespace Goldbach.DS6

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

noncomputable section

open private primeSide_nu from Goldbach.DoubleSieve5Variance

section
open DS5Plan DS5Variance

/-- The proof of DS5's low-arc estimate bounds the full low grid before
restricting to a target spectrum. Expose that bound independently of the
DS5 target-cardinality contract. -/
private theorem whole_low_full_core {R ρ : DSWeight} (hReg : ProfileRegular ρ) (p : Params)
    {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hwin : sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ srBmin X p.primeSide →
      gridMean (P X) (srWitness X (grid (P X)) d (srBmin X p.primeSide / x X))
          (step R ρ X d) ≤
        C * x X * L X ^ K * (srBmin X p.primeSide / x X + x X ^ (-(1 / 8 : ℝ)))) :
    sr2Eventually fun X =>
      gridMean (P X) ((grid (P X)).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (whole R ρ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xw, hXw, hwinX⟩ := hwin
  obtain ⟨Cρ, hCρ, Xρ, hXρ, hρX⟩ := hReg
  obtain ⟨Cm, hCm, hpre⟩ := DsA2.prefix_arc_le
  obtain ⟨Xm, hXm, hpreX⟩ := hpre p.primeSide
  set D₀ : ℝ := 2 * Cρ * (7 + Cm) with hD₀
  obtain ⟨Xa, -, hBa⟩ := ps_log_budget_of (8 * C) (1 / 10) K (by norm_num)
  obtain ⟨Xb, -, hBb⟩ := ps_log_budget_of (4 * D₀ ^ 2) (1 / 2) 6 (by norm_num)
  refine ⟨max (max Xw Xρ) (max Xm (max Xa Xb)),
    hXw.trans ((le_max_left _ _).trans (le_max_left _ _)), fun X hX => ?_⟩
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
  exact hmean.trans (DsA2.low_numeric hx1 hL0 hC hBm (Nat.floor_le hBm0.le) hBa' hBb')

private theorem whole_low_full {R ρ : DSWeight} (hW : dsWholeWindow (step R ρ))
    (hReg : ProfileRegular ρ) (p : Params) :
    sr2Eventually fun X =>
      gridMean (P X) ((grid (P X)).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (whole R ρ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨C, K, hC, hwin⟩ := hW
  refine whole_low_full_core (K := K) hReg p hC ⟨4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hw0, hw2, hsteps⟩ := bmin_facts p hX
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have h := hwin X d (by omega) hd hdX (srBmin X p.primeSide / x X) (grid (P X))
    (step R ρ X d) hw0 hw2 (subset_refl _)
    (fun k _ => by linarith only [norm_nonneg (step R ρ X d (α_k X k))])
  rwa [hmax] at h

end

private def varianceProxy : DS5Plan.Params where
  a := 3 / 20
  gap := by norm_num [DS5Plan.theta]
  a_lt := by norm_num
  r := 1 / 1000
  r_pos := by norm_num
  r_le := by norm_num
  stop_slack := by norm_num [DS5Plan.theta]

private theorem variance_cutoff_eq (p : RangeParams) (X : ℕ) :
    srR₀ X p.primeSide = srR₀ X varianceProxy.primeSide := by
  rw [srR₀, srR₀, p.nu_eq, primeSide_nu]

private theorem variance_height_eq (p : RangeParams) (X : ℕ) :
    srBmin X p.primeSide = srBmin X varianceProxy.primeSide := by
  rw [srBmin, srBmin, p.nu_eq, primeSide_nu]

private theorem wholeTransform_eq_proxy (b : Branch) (p : RangeParams) (X : ℕ) :
    b.wholeTransform p.primeSide X = DS5Plan.whole b.whole b.profile X varianceProxy := by
  have he : b.center p.primeSide X = DS5Plan.center b.whole b.profile X varianceProxy := by
    funext n
    simp only [Branch.center, DS5Plan.center, variance_cutoff_eq]
  simp only [Branch.wholeTransform, DS5Plan.whole, he]

private theorem branch_envelope (b : Branch) (p : RangeParams)
    (hReg : DS5Plan.ProfileRegular b.profile) :
    sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
      ∀ d : ℕ, 1 ≤ d → d ≤ X →
        ‖b.wholeTransform p.primeSide X (α_k X k) - b.stepTransform X d (α_k X k)‖ ≤
          x X ^ (2 * srEps p.primeSide) * (x X / B_k X k) := by
  obtain ⟨C, hC, Xρ, hXρ, hReg⟩ := hReg
  obtain ⟨Xe, hXe, hEnv⟩ := DsA1.prefix_envelope p.primeSide
  have hε := eps_pos p.primeSide
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (2 * C) (srEps p.primeSide) 0 hε
  refine ⟨max Xe (max Xρ Xb), hXe.trans (le_max_left ..), ?_⟩
  intro X hX k hk hB d hd hdX
  have hXe' := (le_max_left Xe (max Xρ Xb)).trans hX
  have hXρ' := (le_max_left Xρ Xb).trans ((le_max_right Xe (max Xρ Xb)).trans hX)
  have hXb' := (le_max_right Xρ Xb).trans ((le_max_right Xe (max Xρ Xb)).trans hX)
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  obtain ⟨hρn, hρv⟩ := hReg X hXρ'
  let E := srEnvelope X p.primeSide k
  have hBpos : 0 < B_k X k := (Real.rpow_pos_of_pos hx _).trans_le hB
  have hE : 0 ≤ E := by dsimp [E, srEnvelope]; positivity
  have hdiff := DS5Variance.profile_diff_le (R := b.whole) varianceProxy hρn hρv hX1 d
    (α_k X k) hE (fun N hN hNY => by
      rw [← variance_cutoff_eq p X]
      exact hEnv X hXe' k hk hB d hd hdX N hN hNY)
  have hbudget : 2 * C ≤ x X ^ srEps p.primeSide := by
    simpa [abs_of_pos hC] using hBudget X hXb'
  rw [wholeTransform_eq_proxy]
  calc
    _ ≤ 2 * C * E := hdiff
    _ ≤ x X ^ srEps p.primeSide * E := mul_le_mul_of_nonneg_right hbudget hE
    _ = _ := by dsimp [E, srEnvelope]; rw [← mul_assoc, ← Real.rpow_add hx, two_mul]

/-- Supply the four whole-factor inputs of the DS6 range adapter from
profile regularity, the atom bound and the exact step-window estimate. -/
theorem branch_wholeOK_of_window (b : Branch) (p : RangeParams) {B : ℝ}
    (hB : 0 < B) (hAtom : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |b.whole X n| ≤ B * L X)
    (hReg : DS5Plan.ProfileRegular b.profile) (hWindow : dsWholeWindow b.stepTransform) :
    WholeOK (b.wholeTransform p.primeSide) b.stepTransform p := by
  refine ⟨?_, ?_, ?_, hWindow⟩
  · obtain ⟨C, hC, h⟩ := DS5Variance.whole_norm (ρ := b.profile) hB hAtom hReg
    obtain ⟨X₀, hX₀, h₀⟩ := h varianceProxy
    exact ⟨C, hC, X₀, hX₀, fun X hX => by
      simpa only [wholeTransform_eq_proxy] using h₀ X hX⟩
  · obtain ⟨X₀, hX₀, h⟩ := whole_low_full hWindow hReg varianceProxy
    refine ⟨X₀, hX₀, fun X hX A _ => ?_⟩
    rw [wholeTransform_eq_proxy, variance_height_eq]
    refine (Rows.gridMean_mono (P X) (filter_subset_filter _ ?_) _).trans (h X hX)
    exact filter_subset _ _
  · exact ⟨2 * srEps p.primeSide, by linarith [eps_pos p.primeSide], le_rfl, branch_envelope b p hReg⟩

/-- The centered step variance is enough for the whole input at every
range record, including targets below the DS5 exponent. -/
theorem branch_wholeOK_of_stepVariance (b : Branch) (p : RangeParams) {B t : ℝ}
    (hB : 0 < B) (ht : 1 / 8 ≤ t)
    (hAtom : sr2Eventually fun X => ∀ n ∈ Icc 1 (Y X), |b.whole X n| ≤ B * L X)
    (hReg : DS5Plan.ProfileRegular b.profile) (hV : DS5Variance.StepVariance b.stepTransform t) :
    WholeOK (b.wholeTransform p.primeSide) b.stepTransform p :=
  branch_wholeOK_of_window b p hB hAtom hReg (DS5Variance.wholeWindow_of_stepVariance ht hV)

end

end Goldbach.DS6
