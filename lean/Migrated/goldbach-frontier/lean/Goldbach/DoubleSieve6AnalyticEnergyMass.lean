import Goldbach.DoubleSieve6AnalyticEnergyRows
import Goldbach.DoubleSieve6RangeMass
import Batteries.Tactic.OpenPrivate

/-! The usable spectrum and the good tuple rows for the DS6 mixed test. -/

namespace Goldbach.DS6

open Finset EnergyK EnergySeventh
open EnergyDS4 (ed4Good small_mean_le7)
open DoubleSieveClosing (usable_subset_upper usable_subset_grid eventually_L_ge mixed_average_sq_le
  avg_le' avg_filter_add' mixed_nonneg' mixed_avg_sq_le' discarded_mixed_le')
open SieveRangeClosing (x_pos one_le_x L_pos lambda_pos eps_pos)
open SieveRangeShell (target_fourier_le)
open scoped Classical

noncomputable section

open private gridMean_complex_sum_le rect_count_le gridMean_biUnion_le
  from Goldbach.DoubleSieve5ClosingAuxMass

/-- A restricted square saving on the upper spectrum of effective-size targets. -/
def EnergyThin (T : TypeSum) (p : RangeParams) (k : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ sr2Eventually fun X =>
    ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X) ≤ C * x X ^ (1 - δ)

/-- After the three spectral losses the usable set of the factor keeps the mixed mass `c x/2`. -/
theorem energy_usable_mass (W : DSWeight) (p : RangeParams) (k : ℕ) (hk : 1 ≤ k) (Fp : ℕ → ℝ → ℂ)
    (e c CF CW : ℝ)
    (hc : 0 < c) (hCF : 0 < CF) (hCW : 0 < CW) (he : e ≤ 2 * srEps p.primeSide)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2)
    (hLow : sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (Fp X) ≤
        x X ^ (1 - (1 / 200 : ℝ))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      c * x X * m A ≤ srAvg X (grid (P X))
        (fun k => dsMixed (Fp X) W X k * ‖gridFourier (Aℤ A) (P X) k‖) →
      c * x X / 2 ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) := by
  let p₀ := p.primeSide
  let b := c / 8
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xn, hXn, hNormAt⟩ := hFn
  obtain ⟨Xw, _, hWeightAt⟩ := hWn
  obtain ⟨Xl, _, hLowAt⟩ := hLow
  obtain ⟨Xe, _, hEnergyAt⟩ := level_energy7 (srEps p₀) (eps_pos p₀) k hk
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge ((CF + CW) / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (8 * CW / b ^ 2) (1 / 100) (10 * k + 2) (by norm_num)
  obtain ⟨Xc, _, hBudgetLow⟩ := ps_log_budget_of (CW / b ^ 2) (1 / 200) 2 (by norm_num)
  let X₁ := max Xn (max Xw (max Xl (max Xe (max Xg (max Xb Xc)))))
  refine ⟨X₁, hXn.trans (le_max_left _ _), fun X hX A hA hTestAt => ?_⟩
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxl, hxe, hxg, hxb, hxc⟩ := hX
  have hX3 : 3 ≤ X := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ effSize k A := hA.effective_size
  have hNonempty : A.Nonempty := hA.2.1
  have hm := m_pos hNonempty
  obtain ⟨-, hEnergyX⟩ := hEnergyAt X hxe
  have hBmin : 1 ≤ srBmin X p₀ :=
    Real.one_le_rpow (one_le_x hX3) (by rw [p.nu_eq]; norm_num)
  have hF := hNormAt X hxn
  have hWhat := hWeightAt X hxw
  let mixed := dsMixed (Fp X) W X
  let test (k : ℕ) := mixed k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : c * x X ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A := by ring
      _ ≤ _ := hTestAt
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test, mixed]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ mixed k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg' _ W X k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p₀ ≤ B_k X k
  let upper := srUpper X A (srBmin X p₀)
  let small := upper.filter fun k =>
    ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside mixed ≤ (CF + CW) * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (Fp X)).trans hF
      refine (mixed_avg_sq_le' hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans ?_)
      have hprod : CF * CW ≤ (CF + CW) ^ 2 := by nlinarith only [hCF, hCW]
      calc
        CF * x X * L X ^ 2 * (CW * x X * L X ^ 2) = (CF * CW) * (x X * L X ^ 2) ^ 2 := by ring
        _ ≤ (CF + CW) ^ 2 * (x X * L X ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = _ := by ring
    have hlog : (CF + CW) / b ≤ L X ^ 3 := (hLogAt X hxg).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * mixed k) := by
        refine avg_le' fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg' _ W X k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside mixed := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * ((CF + CW) * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = (CF + CW) * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * CW / b ^ 2) * L X ^ (10 * k + 2) ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * CW / b ^ 2 by positivity)] using hBudget X hxb
  have hEnergyBudget : 8 * x X * L X ^ (10 * k) / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (CW * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * CW / b ^ 2) * L X ^ (10 * k + 2)) * (b ^ 2 * x X) := by
        rw [show L X ^ (10 * k + 2) = L X ^ (10 * k) * L X ^ 2 from pow_add _ _ _]
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) := by
    have hbl : (CW / b ^ 2) * L X ^ 2 ≤ x X ^ (1 / 200 : ℝ) := by
      simpa only [abs_of_pos (show 0 < CW / b ^ 2 by positivity)] using hBudgetLow X hxc
    refine (hLowAt X hxl A hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      x X ^ (1 - (1 / 200 : ℝ)) * (CW * L X ^ 2) =
          b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * ((CW / b ^ 2) * L X ^ 2)) := by
        field_simp [hb.ne']
      _ ≤ b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * x X ^ (1 / 200 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 - (1 / 200 : ℝ) + 1 / 200 = 1 by ring, Real.rpow_one]
  have hε := (show srEps p.primeSide ≤ 1 / 60000 by rw [p.eps_eq]; linarith [p.r_le])
  have hSmallEnergy : gridMean (P X) small (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) :=
    (small_mean_le7 (k := k) (Fp X) hX3 he (by rw [p.nu_eq]; linarith only [hε])
      (by linarith only [hε, p.eighth_lt.trans p.gap]) hCard
      (hEnergyX A hNonempty (hA.support) _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hUpperGrid) hWhat
        hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add' X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add' X _ _ (fun k => srBmin X p₀ ≤ B_k X k)
  have hSplitUsable : srAvg X (dsUsable (Fp X) X p₀ e A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add' X _ _ (fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖)
  have hUsableBound := avg_le' (X := X) (E := dsUsable (Fp X) X p₀ e A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  change _ ≤ srAvg X (dsUsable (Fp X) X p₀ e A) mixed
  have hcx : 0 < c * x X := mul_pos hc hx
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound, hcx]

theorem energy_bad_rectangle (p : RangeParams) {bs : Boxes} {R : RectSum}
    (hSizes : BoxDim bs p) (hModes : Modes R bs p) (k : ℕ) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      ∀ b ∈ bs X, ∀ E : Finset ℕ, E ⊆ srSpec X A →
      (∀ j ∈ E, row7 X A k b j ≤ height7 X p.primeSide A k b.2) →
      gridMean (P X) E (R X b) ≤ x X ^ (1 + 9 * srEps p.primeSide) * srV X p.primeSide := by
  let p₀ := p.primeSide
  obtain ⟨Xs, hXs, hsizes⟩ := hSizes
  obtain ⟨Xm, _, hmodes⟩ := hModes
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of 8 (srEps p₀) (10 * k) (eps_pos p₀)
  refine ⟨max Xs (max Xm (max Xl k)), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX A hA b hb E hE hrow
  simp only [max_le_iff] at hX
  obtain ⟨hxs, hxm, hxl, hkX⟩ := hX
  have hX3 := hXs.trans hxs
  have hx := x_pos hX3
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hL := L_pos X
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hηk : 0 < srEta X ^ (2 * k) := pow_pos hη _
  have hm := m_pos hA.2.1
  have hmk : 0 < m A ^ (2 * k) := pow_pos hm _
  have hsupp : ∀ n ∈ A, X ≤ n ∧ n ≤ 2 * X :=
    fun n hn => mem_Icc.mp (hA.support hn)
  have hgrid : E ⊆ range (P X) := hE.trans (filter_subset _ _)
  let c₀ : ℝ := (srEta X * m A) ^ k
  have hc₀ : 0 < c₀ := pow_pos (mul_pos hη hm) _
  have hc₀sq : c₀ ^ 2 = srEta X ^ (2 * k) * m A ^ (2 * k) := by
    simp only [c₀]
    rw [← pow_mul, mul_pow, mul_comm k 2]
  have hspec : ∀ j ∈ E, c₀ ≤ ‖gridFourierMap (tuples A k) tupleSum (P X) j‖ := by
    intro j hj
    rw [gridFourierMap_tuples, norm_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη.le hm.le) (mem_filter.mp (hE hj)).2 k
  obtain ⟨hM, hN, hprod, _, _⟩ := (hsizes X hxs).2 b hb
  obtain ⟨J, coeff, T, hexpand, hsides, houter, hinner⟩ := hmodes X hxm b hb
  have hprod' : (b.1 : ℝ) * (b.2 : ℝ) ≤ 2 * x X := by
    unfold Y at hprod
    unfold x
    exact_mod_cast hprod
  let B : ℝ := x X ^ srEps p₀
  have hB : 0 ≤ B := Real.rpow_nonneg hx.le _
  have hv : 0 < srV X p₀ := Real.rpow_pos_of_pos hx _
  let bound : ℝ := 8 * x X * B ^ 4 * srV X p₀ / srEta X ^ (2 * k)
  have hbound : 0 ≤ bound := by positivity
  let Z (h : Fin J) (j : ℕ) (α : ℝ) := bilinSum ((T h).a j) ((T h).b j) b.1 b.2 α
  have hmode (h : Fin J) (j : ℕ) :
      gridMean (P X) E (Z h j) ≤ bound := by
    have hcoeff := (hsides h).2.2
    have hs := weighted_schur_map (tuples A k) tupleSum ((k * (2 * X) : ℕ) : ℤ) (P X) b.1 b.2
      (fun t ht => tupleSum_mem hsupp ht) (grid_no_wrap_k (by omega) hkX hprod) hM hN E hgrid
      c₀ (height7 X p₀ A k b.2) hc₀ (by unfold height7; positivity) hspec hrow
      ((T h).a j) ((T h).b j) B B (fun i => (hcoeff j i).1) (fun i => (hcoeff j i).2)
    calc
      _ ≤ (4 * (b.1 : ℝ) * B ^ 2 * B ^ 2 * (P X : ℝ) * height7 X p₀ A k b.2 / c₀ ^ 2) /
          (P X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP.le
        simpa only [Z, gridPoint] using hs
      _ = 4 * ((b.1 : ℝ) * (b.2 : ℝ)) * B ^ 4 * srV X p₀ / srEta X ^ (2 * k) := by
        rw [height7, hc₀sq]
        field_simp [hP.ne', hηk.ne', hmk.ne']
      _ ≤ 4 * (2 * x X) * B ^ 4 * srV X p₀ / srEta X ^ (2 * k) := by gcongr
      _ = bound := by dsimp only [bound]; ring
  have hweight (j : ℕ) (hj : j ∈ range (U_N b.2)) : 0 ≤ modeWeight b.2 j := by
    have hj' : (j : ℝ) ≤ (U_N b.2 : ℝ) := Nat.cast_le.mpr (mem_range.mp hj).le
    unfold modeWeight
    exact div_nonneg (by norm_num) (add_nonneg zero_le_one
      (le_min (Nat.cast_nonneg j) (sub_nonneg.mpr hj')))
  have hpiece (h : Fin J) :
      gridMean (P X) E (T h).val ≤ B ^ 2 * bound := by
    obtain ⟨hTM, hTN, _⟩ := hsides h
    have heq : (T h).val = fun α => ∑ j ∈ range (U_N b.2), (modeWeight b.2 j : ℂ) * Z h j α := by
      funext α
      simp only [Piece.val, hTM, hTN, Z]
    calc
      _ ≤ (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ^ 2 * bound := by
        rw [heq]
        exact Rows.gridMean_weighted_sum_le (P X) E (range (U_N b.2)) _ (Z h) bound
          hweight (fun j _ => hmode h j)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hbound
        exact pow_le_pow_left₀ (sum_nonneg hweight) hinner 2
  have hscale : 8 / srEta X ^ (2 * k) ≤ B := calc
    _ = 8 * L X ^ (10 * k) := div_eta_pow X k 8
    _ ≤ _ := by simpa only [abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num)] using hlogs X hxl
  have hrect : R X b = fun α =>
      ∑ h, coeff h * (T h).val α := funext hexpand
  calc
    _ ≤ (∑ h, ‖coeff h‖) ^ 2 * (B ^ 2 * bound) := by
      rw [hrect]
      exact gridMean_complex_sum_le (P X) E _ _ _ _ (fun h _ => hpiece h)
    _ ≤ B ^ 2 * (B ^ 2 * bound) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) houter 2)
        (by positivity)
    _ = (x X * B ^ 8 * srV X p₀) * (8 / srEta X ^ (2 * k)) := by dsimp only [bound]; ring
    _ ≤ (x X * B ^ 8 * srV X p₀) * B := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (x X ^ (1 : ℝ) * (x X ^ srEps p₀) ^ (9 : ℕ)) * srV X p₀ := by
      rw [Real.rpow_one]
      dsimp only [B]
      ring
    _ = _ := by
      change _ = x X ^ (1 + 9 * srEps p₀) * srV X p₀
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      norm_num [mul_comm (srEps p₀)]


theorem energy_good_mass (p : RangeParams) (k : ℕ) {bs : Boxes} {R : RectSum} {W : DSWeight} {T E : TypeSum}
    (hSizes : BoxDim bs p) (hDecomp : Decomp W T E R bs) (hTypeI : EnergyThin T p k)
    (hExtra : EnergyThin E p k) (hModes : Modes R bs p) (Fp : ℕ → ℝ → ℂ) (e gap CF CW : ℝ)
    (hgap : 0 < gap) (hCF : 0 < CF) (hCW : 0 < CW)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2) :
    sr2Eventually fun X => ∀ A : Finset ℕ, EnergyTarget X p.a k A →
      2 * (gap * x X) ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) →
      ∃ b ∈ bs X,
        x X / L X ^ 5 ≤ gridMean (P X) (ed4Good (Fp X) X p.primeSide e A k b) (Fp X) := by
  let p₀ := p.primeSide
  obtain ⟨Xn, hXn, hnorms⟩ := hFn
  obtain ⟨Xw, _, hweight⟩ := hWn
  obtain ⟨Xb, _, hbad⟩ := energy_bad_rectangle p hSizes hModes k
  obtain ⟨Xs, _, hsizes⟩ := hSizes
  obtain ⟨Xd, _, hdecomp⟩ := hDecomp
  obtain ⟨δI, CI, hδI, hCI, Xi, _, htypeI⟩ := hTypeI
  obtain ⟨δE, CE, hδE, hCE, Xe, _, hextra⟩ := hExtra
  let δ := min (srEps p₀) (min δI δE)
  have hδ : 0 < δ := lt_min (eps_pos p₀) (lt_min hδI hδE)
  have hδε : δ ≤ srEps p₀ := min_le_left _ _
  have hδI' : δ ≤ δI := (min_le_right _ _).trans (min_le_left _ _)
  have hδE' : δ ≤ δE := (min_le_right _ _).trans (min_le_right _ _)
  let Cbad := 4 * CI + 4 + 2 * CE
  let K := max 4 (Cbad * CF / gap ^ 2)
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _)
  obtain ⟨Xl, _, hlogs⟩ := ps_log_budget_of K δ 2 hδ
  obtain ⟨Xf, _, hLlarge⟩ := eventually_L_ge (4 * CW / gap ^ 2 + 1)
  refine ⟨max Xn (max Xw (max Xs (max Xd (max Xi (max Xe (max Xb (max Xl Xf))))))),
    hXn.trans (le_max_left _ _), ?_⟩
  intro X hX A hA hU
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxs, hxd, hxi, hxe, hxb, hxl, hxf⟩ := hX
  have hX3 := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  let U := dsUsable (Fp X) X p₀ e A
  let G := (bs X).biUnion (ed4Good (Fp X) X p₀ e A k)
  let bad := U \ G
  have hG : G ⊆ U := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hBadUpper : bad ⊆ srUpper X A (srBmin X p₀) :=
    sdiff_subset.trans (usable_subset_upper _ _ _ _ _)
  have hBadSpec : bad ⊆ srSpec X A := hBadUpper.trans (filter_subset _ _)
  have hF := hnorms X hxn
  have hW := hweight X hxw
  have hUgrid : U ⊆ grid (P X) := usable_subset_grid _ _ _ _ _
  have hlogbudget : K * L X ^ 2 ≤ x X ^ δ := by
    simpa only [abs_of_nonneg hK] using hlogs X hxl
  have hcard : ((bs X).card : ℝ) ≤ 4 * L X ^ 2 := rect_count_le hX3 (hsizes X hxs).1
  have hcardpower : ((bs X).card : ℝ) ≤ x X ^ srEps p₀ := calc
    _ ≤ 4 * L X ^ 2 := hcard
    _ ≤ K * L X ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ x X ^ δ := hlogbudget
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_x hX3) hδε
  have hrows (b : ℕ × ℕ) (hb : b ∈ bs X) (j : ℕ) (hj : j ∈ bad) :
      row7 X A k b j ≤ height7 X p₀ A k b.2 := by
    obtain ⟨hku, hkG⟩ := mem_sdiff.mp hj
    exact le_of_not_ge (fun hrow => hkG (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hku, hrow⟩⟩))
  let rectSum : ℝ → ℂ := fun α => ∑ b ∈ bs X, R X b α
  have hrectSum : gridMean (P X) bad rectSum ≤ x X ^ (1 - srEps p₀) := calc
    _ ≤ ((bs X).card : ℝ) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) := by
      simpa only [rectSum, Complex.ofReal_one, one_mul, sum_const, nsmul_eq_mul, mul_one] using
        Rows.gridMean_weighted_sum_le (P X) bad (bs X) (fun _ => 1) (R X)
          (x X ^ (1 + 9 * srEps p₀) * srV X p₀) (fun _ _ => zero_le_one)
          (fun b hb => hbad X hxb A hA b hb bad hBadSpec (hrows b hb))
    _ ≤ (x X ^ srEps p₀) ^ 2 * (x X ^ (1 + 9 * srEps p₀) * srV X p₀) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardpower 2)
        (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
    _ = x X ^ (srEps p₀ * (2 : ℕ) + (1 + 9 * srEps p₀ + -srLambda p₀)) := by
      rw [srV, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (one_le_x hX3)
      unfold srEps
      norm_num
      linarith only [lambda_pos p₀]
  have hpower (s : ℝ) (hs : δ ≤ s) : x X ^ (1 - s) ≤ x X ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_x hX3) (sub_le_sub_left hs 1)
  have htype : gridMean (P X) bad (T X) ≤ CI * x X ^ (1 - δ) :=
    (Rows.gridMean_mono (P X) hBadUpper _).trans
      ((htypeI X hxi A hA).trans (mul_le_mul_of_nonneg_left (hpower δI hδI') hCI.le))
  have herr : gridMean (P X) bad (E X) ≤ CE * x X ^ (1 - δ) :=
    (Rows.gridMean_mono (P X) hBadUpper _).trans
      ((hextra X hxe A hA).trans (mul_le_mul_of_nonneg_left (hpower δE hδE') hCE.le))
  have hWbad : gridMean (P X) bad (dsWhat W X) ≤ Cbad * x X ^ (1 - δ) := by
    have heq : dsWhat W X = fun α => (T X α + rectSum α) + E X α :=
      funext (hdecomp X hxd)
    have hsum := Rows.gridMean_add_le (P X) bad (T X) rectSum
    have htotal := Rows.gridMean_add_le (P X) bad (fun α => T X α + rectSum α) (E X)
    rw [heq]
    dsimp only [Cbad]
    linarith only [htotal, hsum, htype, hrectSum.trans (hpower _ hδε), herr]
  have hbadMixed : srAvg X bad (dsMixed (Fp X) W X) ≤ gap * x X := by
    have hFbad : gridMean (P X) bad (Fp X) ≤ CF * x X * L X ^ 2 :=
      (Rows.gridMean_mono (P X) (sdiff_subset.trans hUgrid) (Fp X)).trans hF
    have hbudget : (Cbad * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - δ) ≤ x X := calc
      _ ≤ x X ^ δ * x X ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (Cbad * CF / gap ^ 2))
            (sq_nonneg _)).trans hlogbudget)
          (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (CF * x X * L X ^ 2) * (Cbad * x X ^ (1 - δ)) :=
        (mixed_average_sq_le (Fp X) W X bad).trans (mul_le_mul hFbad hWbad
          (Rows.gridMean_nonneg (P X) bad (dsWhat W X)) (by positivity))
      _ = (gap ^ 2 * x X) * ((Cbad * CF / gap ^ 2) * L X ^ 2 * x X ^ (1 - δ)) := by
        field_simp [hgap.ne']
      _ ≤ (gap ^ 2 * x X) * x X := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  have hsplit : srAvg X bad (dsMixed (Fp X) W X) + srAvg X G (dsMixed (Fp X) W X) =
      srAvg X U (dsMixed (Fp X) W X) := by
    simp only [srAvg, bad, ← add_div, sum_sdiff hG]
  have hgoodMixed : gap * x X ≤ srAvg X G (dsMixed (Fp X) W X) := by
    linarith only [hsplit, hbadMixed, hU]
  have hprime : (gap * x X) ^ 2 ≤ gridMean (P X) G (Fp X) * (CW * x X * L X ^ 2) := calc
    _ ≤ srAvg X G (dsMixed (Fp X) W X) ^ 2 := pow_le_pow_left₀ (by positivity) hgoodMixed 2
    _ ≤ gridMean (P X) G (Fp X) * gridMean (P X) G (dsWhat W X) :=
      mixed_average_sq_le (Fp X) W X G
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Rows.gridMean_mono (P X) (hG.trans hUgrid) _).trans hW)
      (Rows.gridMean_nonneg (P X) G (Fp X))
  by_contra! hnone
  have hcover : gridMean (P X) G (Fp X) ≤ (4 * L X ^ 2) * (x X / L X ^ 5) := calc
    _ ≤ ∑ b ∈ bs X, gridMean (P X) (ed4Good (Fp X) X p₀ e A k b) (Fp X) :=
      gridMean_biUnion_le (P X) _ _ _
    _ ≤ ∑ _b ∈ bs X, x X / L X ^ 5 := sum_le_sum fun b hb => (hnone b hb).le
    _ = ((bs X).card : ℝ) * (x X / L X ^ 5) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbig : 4 * CW / gap ^ 2 < L X := by linarith only [hLlarge X hxf]
  have hsmall : ((4 * L X ^ 2) * (x X / L X ^ 5)) * (CW * x X * L X ^ 2) <
      (gap * x X) ^ 2 := calc
    _ = 4 * CW * x X ^ 2 / L X := by field_simp [hL.ne']
    _ < _ := (div_lt_iff₀ hL).mpr (by
      calc
        _ < (L X * gap ^ 2) * x X ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_pos hgap)).mp hbig) (sq_pos_of_pos hx)
        _ = _ := by ring)
  exact (not_lt_of_ge hprime) ((mul_le_mul_of_nonneg_right hcover (by positivity)).trans_lt hsmall)

end

end Goldbach.DS6
