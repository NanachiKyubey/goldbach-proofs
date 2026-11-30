import Mathlib
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle GoldbachBeaumont GoldbachBeaumontMainArc
open GoldbachBeaumontFourier GoldbachBeaumontParameters GoldbachBeaumontLocalBessel

namespace Conjectures.Cuts.Task9737d508b14af081cb97420a_aux

noncomputable section

private theorem fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  · let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
    have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
      unfold phase c
      congr 1
      push_cast
      ring
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (by exact_mod_cast hm)
        (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero)
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

theorem integral_eq_pair_sum (L D n Y : ℕ) (hY : L + D + 1 ≤ Y) :
    (∫ t in (0 : ℝ)..1, BulkCircle.integrand L D n t) =
      ∑ k ∈ Finset.range (Y + 1),
        (if k ≤ n ∧ n - k ≤ Y then
          ((BulkCircle.ww L D k * BulkCircle.ww L D (n - k) : ℝ) : ℂ) else 0) := by
  let I := Finset.range (Y + 1)
  let w := BulkCircle.ww L D
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by
    dsimp [term, phase]
    fun_prop
  have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  unfold BulkCircle.integrand
  simp_rw [BulkCircle.as_mask Y L D hY]
  change (∫ t in (0 : ℝ)..1,
    (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(n : ℝ) * t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
  by_cases hk : k ≤ n ∧ n - k ≤ Y
  · rw [if_pos hk, Finset.sum_eq_single (n - k)]
    · simp [w, show (k : ℤ) + (n - k : ℕ) - n = 0 by omega]
    · intro j _ hj
      simp [show (k : ℤ) + j - n ≠ 0 by omega]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [show (k : ℤ) + j - n ≠ 0 by omega]

private theorem ww_ne_zero {L D k : ℕ} (h : BulkCircle.ww L D k ≠ 0) :
    L < k ∧ k ≤ L + D + 1 ∧ k.Prime := by
  unfold BulkCircle.ww at h
  by_cases hk : L < k ∧ k ≤ L + D + 1
  · rw [if_pos hk] at h
    refine ⟨hk.1, hk.2, ?_⟩
    unfold primeWeight at h
    by_cases hp : k.Prime
    · exact hp
    · rw [if_neg hp] at h
      exact absurd h (by simp)
  · rw [if_neg hk] at h
    exact absurd h (by simp)

theorem pair_sum_re_le {X y n : ℕ} (hn : n ∈ Finset.Icc y (y + Nat.sqrt X))
    (hY : centralStart X y + centralWidth X + 1 ≤ 3 * X)
    (hcentral : ∀ k : ℕ, centralStart X y < k →
      k ≤ centralStart X y + centralWidth X + 1 → k ≤ n ∧ n ≤ 3 * k ∧ 3 * k ≤ 2 * n) :
    ((∫ t in (0 : ℝ)..1,
        BulkCircle.integrand (centralStart X y) (centralWidth X) n t).re) ≤
      (centralCount n : ℝ) * (Real.log (3 * X : ℕ)) ^ 2 := by
  set L := centralStart X y
  set D := centralWidth X
  set Y := 3 * X
  rw [integral_eq_pair_sum L D n Y hY]
  have hre : ((∑ k ∈ Finset.range (Y + 1),
      (if k ≤ n ∧ n - k ≤ Y then
        ((BulkCircle.ww L D k * BulkCircle.ww L D (n - k) : ℝ) : ℂ) else 0) : ℂ)).re =
      ∑ k ∈ Finset.range (Y + 1),
        (if k ≤ n ∧ n - k ≤ Y then
          BulkCircle.ww L D k * BulkCircle.ww L D (n - k) else 0) := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  rw [hre]
  rw [← Finset.sum_filter]
  let S := ((Finset.range (Y + 1)).filter (fun k => k ≤ n ∧ n - k ≤ Y)).filter
    (fun k => BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≠ 0)
  have hsplit : (∑ k ∈ (Finset.range (Y + 1)).filter (fun k => k ≤ n ∧ n - k ≤ Y),
      BulkCircle.ww L D k * BulkCircle.ww L D (n - k)) =
      ∑ k ∈ S, BulkCircle.ww L D k * BulkCircle.ww L D (n - k) := by
    have h := Finset.sum_filter_add_sum_filter_not
      ((Finset.range (Y + 1)).filter (fun k => k ≤ n ∧ n - k ≤ Y))
      (fun k => BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≠ 0)
      (fun k => BulkCircle.ww L D k * BulkCircle.ww L D (n - k))
    have hz : (∑ k ∈ ((Finset.range (Y + 1)).filter (fun k => k ≤ n ∧ n - k ≤ Y)).filter
        (fun k => ¬ (BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≠ 0)),
        BulkCircle.ww L D k * BulkCircle.ww L D (n - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      simp only [not_not] at hk'
      exact hk'
    linarith
  rw [hsplit]
  have hterm : ∀ k ∈ S, BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≤
      (Real.log (Y : ℕ)) ^ 2 := by
    intro k hk
    have hne : BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≠ 0 :=
      (Finset.mem_filter.mp hk).2
    have h1 : BulkCircle.ww L D k ≠ 0 := fun h => hne (by simp [h])
    have h2 : BulkCircle.ww L D (n - k) ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨hk1, hk2, hpk⟩ := ww_ne_zero h1
    obtain ⟨hq1, hq2, hpq⟩ := ww_ne_zero h2
    have hw1 : BulkCircle.ww L D k ≤ Real.log (Y : ℕ) := by
      rw [BulkCircle.ww, if_pos ⟨hk1, hk2⟩, primeWeight, if_pos hpk]
      exact Real.log_le_log (by exact_mod_cast hpk.pos) (by exact_mod_cast (le_trans hk2 hY))
    have hw2 : BulkCircle.ww L D (n - k) ≤ Real.log (Y : ℕ) := by
      rw [BulkCircle.ww, if_pos ⟨hq1, hq2⟩, primeWeight, if_pos hpq]
      exact Real.log_le_log (by exact_mod_cast hpq.pos) (by exact_mod_cast (le_trans hq2 hY))
    have hn1 : 0 ≤ BulkCircle.ww L D k := by
      rw [BulkCircle.ww, if_pos ⟨hk1, hk2⟩, primeWeight, if_pos hpk]
      exact Real.log_nonneg (by exact_mod_cast hpk.one_le)
    have hn2 : 0 ≤ BulkCircle.ww L D (n - k) := by
      rw [BulkCircle.ww, if_pos ⟨hq1, hq2⟩, primeWeight, if_pos hpq]
      exact Real.log_nonneg (by exact_mod_cast hpq.one_le)
    have hY0 : 0 ≤ Real.log (Y : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
    calc BulkCircle.ww L D k * BulkCircle.ww L D (n - k)
        ≤ Real.log (Y : ℕ) * BulkCircle.ww L D (n - k) :=
          mul_le_mul_of_nonneg_right hw1 hn2
      _ ≤ Real.log (Y : ℕ) * Real.log (Y : ℕ) := mul_le_mul_of_nonneg_left hw2 hY0
      _ = (Real.log (Y : ℕ)) ^ 2 := by ring
  have hsub : S ⊆ centralPrimes n := by
    intro k hk
    have hne : BulkCircle.ww L D k * BulkCircle.ww L D (n - k) ≠ 0 :=
      (Finset.mem_filter.mp hk).2
    have h1 : BulkCircle.ww L D k ≠ 0 := fun h => hne (by simp [h])
    have h2 : BulkCircle.ww L D (n - k) ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨hk1, hk2, hpk⟩ := ww_ne_zero h1
    obtain ⟨hq1, hq2, hpq⟩ := ww_ne_zero h2
    have hc := hcentral k hk1 hk2
    exact mem_centralPrimes.mpr ⟨hpk, hc.1, hpq, hc.2.1, hc.2.2⟩
  calc (∑ k ∈ S, BulkCircle.ww L D k * BulkCircle.ww L D (n - k))
      ≤ ∑ _k ∈ S, (Real.log (Y : ℕ)) ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (Real.log (Y : ℕ)) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (centralCount n : ℝ) * (Real.log (Y : ℕ)) ^ 2 := by
        have hc : S.card ≤ centralCount n := Finset.card_le_card hsub
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

theorem rep_lower {X y n : ℕ} (hX : 3 ≤ X) (hn : n ∈ Finset.Icc y (y + Nat.sqrt X))
    (hY : centralStart X y + centralWidth X + 1 ≤ 3 * X)
    (hcentral : ∀ k : ℕ, centralStart X y < k →
      k ≤ centralStart X y + centralWidth X + 1 → k ≤ n ∧ n ≤ 3 * k ∧ 3 * k ≤ 2 * n)
    (hW : (X : ℝ) / 8192 ≤ (∫ t in (0 : ℝ)..1,
        BulkCircle.integrand (centralStart X y) (centralWidth X) n t).re) :
    (X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2) ≤
      (((Finset.range (n + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ) := by
  have h1 := pair_sum_re_le hn hY hcentral
  have hXr : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX3 : ((3 * X : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hlog3 : Real.log (3 * X : ℕ) ≤ 2 * Real.log (X : ℝ) := by
    have hle : Real.log (3 * X : ℕ) ≤ Real.log ((X : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hX3
    have hp : Real.log ((X : ℝ) ^ 2) = 2 * Real.log (X : ℝ) := by
      rw [Real.log_pow]
      ring
    linarith
  have hlog0 : 0 ≤ Real.log (3 * X : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * X))
  have hsq : (Real.log (3 * X : ℕ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ hlog0 hlog3 2
    nlinarith
  have hcount : (X : ℝ) / 8192 ≤ (centralCount n : ℝ) * (Real.log (3 * X : ℕ)) ^ 2 :=
    hW.trans h1
  have hcount2 : (X : ℝ) / 8192 ≤ (centralCount n : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) :=
    hcount.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  have h3 : (X : ℝ) ≤ (centralCount n : ℝ) * (32768 * (Real.log (X : ℝ)) ^ 2) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8192)] at hcount2
    have heq : (8192 : ℝ) * ((centralCount n : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2)) =
        (centralCount n : ℝ) * (32768 * (Real.log (X : ℝ)) ^ 2) := by ring
    linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcc : (X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2) ≤ (centralCount n : ℝ) := by
    refine (div_le_iff₀ (mul_pos (by norm_num) (pow_pos hlogX 2))).mpr ?_
    linarith
  have hsub : centralPrimes n ⊆ (Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - p)) := by
    intro p hp
    have hm := mem_centralPrimes.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.1, hm.2.2.1⟩
  have hcard : centralCount n ≤ ((Finset.range (n + 1)).filter
      (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card := Finset.card_le_card hsub
  exact hcc.trans (by exact_mod_cast hcard)

theorem eventually_window :
    ∀ᶠ X : ℕ in atTop, 1024 ≤ X ∧ ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ((Nat.sqrt X : ℝ) / 8 ≤
        (((Finset.Icc y (y + Nat.sqrt X)).filter (fun n => Even n ∧
          (X : ℝ) / 8192 ≤ (∫ t in (0 : ℝ)..1,
            BulkCircle.integrand (centralStart X y) (centralWidth X) n t).re)).card : ℝ)) ∧
      (∀ n ∈ Finset.Icc y (y + Nat.sqrt X),
        (X : ℝ) / 8192 ≤ (∫ t in (0 : ℝ)..1,
            BulkCircle.integrand (centralStart X y) (centralWidth X) n t).re →
        (X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2) ≤
          (((Finset.range (n + 1)).filter
            (fun p => Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)) := by
  have hgrowth : ∀ᶠ X : ℕ in atTop,
      8 * (24 * (1 + 4 * Real.pi) * 8192 ^ 2) ≤ (logScale X : ℝ) := by
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto
    exact ht.eventually_ge_atTop _
  filter_upwards [GoldbachBeaumontCompletion.actual_local_minor,
    GoldbachBeaumontMainArc.eventually_sqrt_small,
    GoldbachBeaumontMainArc.eventually_major_floor_root 0,
    GoldbachBeaumontFinish.eventual_global_band_energy, hgrowth]
    with X hlocal hsmall hmajor hglobal hgrow
  refine ⟨hsmall.1, fun y hy hy2 => ⟨?_, ?_⟩⟩
  · obtain ⟨hL, hupper, hxD, hcentral, hfreq⟩ :=
      fixed_window_geometry hsmall.1 hsmall.2 hy hy2
    have hX : 0 < X := by omega
    have hroot : 0 < Nat.sqrt X := Nat.sqrt_pos.2 hX
    have hrootR : (0 : ℝ) < (Nat.sqrt X : ℝ) := by exact_mod_cast hroot
    have hgr : (0 : ℝ) < (logScale X : ℝ) := by exact_mod_cast logScale_pos X
    have hS : Continuous (BulkCircle.S (centralStart X y) (centralWidth X)) := by
      unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
      fun_prop
    have hb := masked_square_window_bessel (Nat.sqrt X) y hroot (majorArcs X)ᶜ
      (majorArcs_measurable X).compl _ hS ((3 * X : ℝ) / (logScale X : ℝ) ^ 3)
      (by positivity) (hlocal y hy hy2)
    simp_rw [← GoldbachBeaumontFinish.minorCoefficient_eq_masked] at hb
    have henergy : (∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
        ‖minorCoefficient X y n‖ ^ 2) ≤
        (24 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) / (logScale X : ℝ) := by
      calc _ ≤ _ := hb
        _ ≤ (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) *
              ((3 * X : ℝ) / (logScale X : ℝ) ^ 3)) *
            ((4 * (X : ℝ)) * (logScale X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hglobal y hy hy2) (by positivity)
        _ = _ := by
          field_simp
          ring
    let W : ℕ → ℂ := fun n => ∫ t in (0 : ℝ)..1,
      BulkCircle.integrand (centralStart X y) (centralWidth X) n t
    let Bad := (Finset.Icc y (y + Nat.sqrt X)).filter
      (fun n => Even n ∧ ¬ ((X : ℝ) / 8192 ≤ (W n).re))
    have hbad : ∀ n ∈ Bad, (X : ℝ) / 8192 ≤ ‖minorCoefficient X y n‖ := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnwin := hn'.1
      have heven := hn'.2.1
      have hlt : (W n).re < (X : ℝ) / 8192 := not_le.mp hn'.2.2
      have hmaj : (X : ℝ) / 4096 ≤ (majorCoefficient X y n).re :=
        (centralWidth_floor hsmall.1).trans (hmajor y hy hy2 n hnwin heven)
      have hsplit : majorCoefficient X y n + minorCoefficient X y n = W n :=
        major_add_minor X y n
      have hre : (minorCoefficient X y n).re < -((X : ℝ) / 8192) := by
        have h1 := congrArg Complex.re hsplit
        rw [Complex.add_re] at h1
        dsimp [W] at hlt
        linarith
      have h2 : (X : ℝ) / 8192 ≤ |(minorCoefficient X y n).re| :=
        le_trans (by linarith) (neg_le_abs _)
      exact le_trans h2 (Complex.abs_re_le_norm _)
    have hbadcard : (Bad.card : ℝ) ≤ (Nat.sqrt X : ℝ) / 8 := by
      have h1 : (Bad.card : ℝ) * ((X : ℝ) / 8192) ^ 2 ≤
          ∑ n ∈ Bad, ‖minorCoefficient X y n‖ ^ 2 := by
        calc _ = ∑ _n ∈ Bad, ((X : ℝ) / 8192) ^ 2 := by simp
          _ ≤ ∑ n ∈ Bad, ‖minorCoefficient X y n‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro n hn
            exact pow_le_pow_left₀ (by positivity) (hbad n hn) 2
      have h2 : (Bad.card : ℝ) * ((X : ℝ) / 8192) ^ 2 ≤
          (24 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) /
            (logScale X : ℝ) :=
        h1.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)).trans henergy)
      have h3 : (Bad.card : ℝ) ≤
          ((24 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) /
            (logScale X : ℝ)) / ((X : ℝ) / 8192) ^ 2 :=
        (le_div_iff₀ (by positivity)).mpr h2
      have h4 : ((24 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2) /
          (logScale X : ℝ)) / ((X : ℝ) / 8192) ^ 2 =
          (24 * (1 + 4 * Real.pi) * 8192 ^ 2 * (Nat.sqrt X : ℝ)) / (logScale X : ℝ) := by
        field_simp
      rw [h4] at h3
      refine h3.trans ?_
      refine (div_le_iff₀ hgr).mpr ?_
      have h6 : (Nat.sqrt X : ℝ) * (8 * (24 * (1 + 4 * Real.pi) * 8192 ^ 2)) ≤
          (Nat.sqrt X : ℝ) * (logScale X : ℝ) :=
        mul_le_mul_of_nonneg_left hgrow hrootR.le
      linarith
    let E := (Finset.Icc y (y + Nat.sqrt X)).filter Even
    have hE : (Nat.sqrt X : ℝ) / 2 ≤ (E.card : ℝ) := by
      have hsub : (Finset.Icc ((y + 1) / 2) ((y + Nat.sqrt X) / 2)).image
          (fun m => 2 * m) ⊆ E := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_Icc.mp hm
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, even_two_mul m⟩
      have hinj : Function.Injective (fun m : ℕ => 2 * m) := by
        intro a b h
        dsimp at h
        omega
      have hcard : ((Finset.Icc ((y + 1) / 2) ((y + Nat.sqrt X) / 2)).image
          (fun m => 2 * m)).card =
          (Finset.Icc ((y + 1) / 2) ((y + Nat.sqrt X) / 2)).card :=
        Finset.card_image_of_injective _ hinj
      have hI : (Finset.Icc ((y + 1) / 2) ((y + Nat.sqrt X) / 2)).card =
          (y + Nat.sqrt X) / 2 + 1 - (y + 1) / 2 := Nat.card_Icc _ _
      have hle := Finset.card_le_card hsub
      rw [hcard, hI] at hle
      have hstep : (Nat.sqrt X + 1) / 2 ≤ (y + Nat.sqrt X) / 2 + 1 - (y + 1) / 2 := by omega
      have hnat : Nat.sqrt X ≤ 2 * E.card := by omega
      have hreal : (Nat.sqrt X : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hnat
      linarith
    let G := (Finset.Icc y (y + Nat.sqrt X)).filter
      (fun n => Even n ∧ (X : ℝ) / 8192 ≤ (W n).re)
    have hdisj : Disjoint G Bad := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2.2
      have h2 := (Finset.mem_filter.mp hn2).2.2
      exact h2 h1
    have hunion : G ∪ Bad = E := by
      ext n
      simp only [G, Bad, E, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      tauto
    have hcards : (E.card : ℝ) = (G.card : ℝ) + (Bad.card : ℝ) := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h
      exact_mod_cast h
    have hG : (Nat.sqrt X : ℝ) / 8 ≤ (G.card : ℝ) := by
      have h1 := hE
      rw [hcards] at h1
      linarith [hbadcard]
    simpa only [G, W] using hG
  · intro n hn hW
    obtain ⟨hL, hupper, hxD, hcentral, hfreq⟩ :=
      fixed_window_geometry hsmall.1 hsmall.2 hy hy2
    exact rep_lower (by omega) hn hupper (fun k hk1 hk2 => hcentral n hn k hk1 hk2) hW

theorem main_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, t ≤ n →
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (t : ℝ) →
      c * (((Finset.Icc (n - t) n).filter (fun k => 4 ≤ k ∧ Even k)).card : ℝ) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤
        ∑ k ∈ (Finset.Icc (n - t) n).filter (fun k => 4 ≤ k ∧ Even k),
          (((Finset.range (k + 1)).filter
            (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp eventually_window
  refine ⟨1 / 9437184, by norm_num, 2 * X₀ + 1000000, ?_⟩
  intro n hn t htn hsqrt
  have hn1 : 1000000 ≤ n := by omega
  set X := n / 2
  set H := Nat.sqrt X
  set s := min t (n / 2)
  set K := s / (H + 1)
  have hXeq : X = n / 2 := rfl
  have hHeq : H = Nat.sqrt X := rfl
  have hseq : s = min t (n / 2) := rfl
  have hKeq : K = s / (H + 1) := rfl
  have hX₀le : X₀ ≤ X := by omega
  have hX1024 : 1024 ≤ X := (hX₀ X hX₀le).1
  have hgood := fun (y : ℕ) (hy : X ≤ y) (hy2 : y ≤ 2 * X) =>
    ((hX₀ X hX₀le).2 y hy hy2).1
  have hrep := fun (y : ℕ) (hy : X ≤ y) (hy2 : y ≤ 2 * X) =>
    ((hX₀ X hX₀le).2 y hy hy2).2
  have hXle : X ≤ n := Nat.div_le_self n 2
  have hHsq : H * H ≤ X := by
    rw [hHeq]
    simpa only [sq] using Nat.sqrt_le' X
  have hH3 : 3 ≤ H := by
    have : 32 ≤ H := Nat.le_sqrt.mpr (by omega)
    omega
  have h2X : 2 * X ≤ n := by omega
  have hkey : (H + 1) * (H + 1) ≤ n := by nlinarith
  have hHle : H + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hkey
  have hsqrt' : Real.sqrt (n : ℝ) ≤ (t : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hsqrt
  have hntt : n ≤ t * t := by
    have h1 : (n : ℝ) ≤ (t : ℝ) ^ 2 := (Real.sqrt_le_iff.mp hsqrt').2
    have h2 : (t : ℝ) ^ 2 = ((t * t : ℕ) : ℝ) := by
      push_cast
      ring
    rw [h2] at h1
    exact_mod_cast h1
  have hnlt : n < (t + 1) * (t + 1) := by nlinarith
  have hn_le_t : Nat.sqrt n ≤ t := by
    have hh := (Nat.sqrt_lt).mpr hnlt
    omega
  have hs_ge : H + 1 ≤ s := by
    have h1 : H + 1 ≤ t := le_trans hHle hn_le_t
    have h2 : H + 1 ≤ n / 2 := by
      have hh : 2 * (H + 1) ≤ n := by nlinarith
      omega
    omega
  have hs1 : 1 ≤ s := by omega
  have hK1 : 1 ≤ K := by
    have hh := Nat.div_pos hs_ge (by omega : 0 < H + 1)
    omega
  let y : ℕ → ℕ := fun i => n - s + i * (H + 1)
  let G : ℕ → Finset ℕ := fun i => (Finset.Icc (y i) (y i + H)).filter
    (fun k => Even k ∧ (X : ℝ) / 8192 ≤ (∫ u in (0 : ℝ)..1,
      BulkCircle.integrand (centralStart X (y i)) (centralWidth X) k u).re)
  have hyX : ∀ i < K, X ≤ y i := by
    intro i hi
    have hsle : s ≤ n / 2 := min_le_right t (n / 2)
    dsimp [y]
    omega
  have hy2X : ∀ i < K, y i ≤ 2 * X := by
    intro i hi
    have hi1 : i + 1 ≤ K := hi
    have hmul : i * (H + 1) + (H + 1) ≤ K * (H + 1) := by
      have hh : (i + 1) * (H + 1) ≤ K * (H + 1) := Nat.mul_le_mul_right _ hi1
      rw [Nat.succ_mul] at hh
      omega
    have hdiv : K * (H + 1) ≤ s := Nat.div_mul_le_self s (H + 1)
    dsimp [y]
    omega
  have hGcard : ∀ i ∈ Finset.range K, (H : ℝ) / 8 ≤ ((G i).card : ℝ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact hgood (y i) (hyX i hi') (hy2X i hi')
  have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint G := by
    intro i _ j _ hij
    change Disjoint (G i) (G j)
    rw [Finset.disjoint_left]
    intro k hki hkj
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hki).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hkj).1
    dsimp [y] at h1 h2
    rcases lt_or_gt_of_ne hij with h | h
    · have hmul : i * (H + 1) + (H + 1) ≤ j * (H + 1) := by
        have hh : (i + 1) * (H + 1) ≤ j * (H + 1) := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at hh
        omega
      omega
    · have hmul : j * (H + 1) + (H + 1) ≤ i * (H + 1) := by
        have hh : (j + 1) * (H + 1) ≤ i * (H + 1) := Nat.mul_le_mul_right _ h
        rw [Nat.succ_mul] at hh
        omega
      omega
  have hcardU : ((Finset.range K).biUnion G).card = ∑ i ∈ Finset.range K, (G i).card :=
    Finset.card_biUnion hdisj
  have hUcard : (K : ℝ) * (H : ℝ) / 8 ≤ (((Finset.range K).biUnion G).card : ℝ) := by
    rw [hcardU]
    push_cast
    have h1 : (∑ i ∈ Finset.range K, (H : ℝ) / 8) ≤
        ∑ i ∈ Finset.range K, ((G i).card : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hGcard i hi
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    linarith
  let A := (Finset.Icc (n - t) n).filter (fun k => 4 ≤ k ∧ Even k)
  have hUA : (Finset.range K).biUnion G ⊆ A := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hki⟩
    have h1 := Finset.mem_filter.mp hki
    have hIcc := Finset.mem_Icc.mp h1.1
    dsimp [y] at hIcc
    have hi' := Finset.mem_range.mp hi
    have hmul : i * (H + 1) + (H + 1) ≤ K * (H + 1) := by
      have hh : (i + 1) * (H + 1) ≤ K * (H + 1) := Nat.mul_le_mul_right _ hi'
      rw [Nat.succ_mul] at hh
      omega
    have hdiv : K * (H + 1) ≤ s := Nat.div_mul_le_self s (H + 1)
    have hst : s ≤ t := min_le_left t (n / 2)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by omega, h1.2.1⟩
  have hsum : (((Finset.range K).biUnion G).card : ℝ) *
      ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2)) ≤
      ∑ k ∈ A, (((Finset.range (k + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ) := by
    have e1 : (((Finset.range K).biUnion G).card : ℝ) *
        ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2)) =
        ∑ k ∈ (Finset.range K).biUnion G,
          ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    have e2 : (∑ k ∈ (Finset.range K).biUnion G,
        ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2))) ≤
        ∑ k ∈ (Finset.range K).biUnion G,
          (((Finset.range (k + 1)).filter
            (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hki⟩
      have h1 := Finset.mem_filter.mp hki
      exact hrep (y i) (hyX i (Finset.mem_range.mp hi)) (hy2X i (Finset.mem_range.mp hi))
        k h1.1 h1.2.2
    exact e2.trans (Finset.sum_le_sum_of_subset_of_nonneg hUA
      (fun _ _ _ => Nat.cast_nonneg _))
  have hA3 : (A.card : ℝ) ≤ 3 * (s : ℝ) := by
    have h1 : A.card ≤ t + 1 := by
      calc A.card ≤ (Finset.Icc (n - t) n).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 - (n - t) := Nat.card_Icc _ _
        _ = t + 1 := by omega
    have h2 : A.card ≤ n + 1 := le_trans h1 (by omega)
    rcases le_or_gt t (n / 2) with h | h
    · have hst : s = t := min_eq_left h
      have hr : (A.card : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast h1
      have hs1' : (1 : ℝ) ≤ (t : ℝ) := by
        have hh : 1 ≤ t := by omega
        exact_mod_cast hh
      rw [hst]
      linarith
    · have hst : s = n / 2 := min_eq_right (le_of_lt h)
      have hr : (A.card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2
      have hn2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        have hh : n ≤ 2 * (n / 2) + 1 := by omega
        exact_mod_cast hh
      have hn3 : (n : ℝ) + 1 ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
        have hh : n + 1 ≤ 3 * (n / 2) := by omega
        exact_mod_cast hh
      rw [hst]
      linarith
  have hA12 : (A.card : ℝ) ≤ 12 * (K : ℝ) * (H : ℝ) := by
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    rcases le_or_gt (4 * H) s with h | h
    · have hK4 : (s : ℝ) / (4 * (H : ℝ)) ≤ (K : ℝ) := by
        have hdiv1 : (K : ℝ) * ((H : ℝ) + 1) ≤ (s : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self s (H + 1)
        have hdiv2 : (s : ℝ) < ((K : ℝ) + 1) * ((H : ℝ) + 1) := by
          have hh : s < (K + 1) * (H + 1) :=
            (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self K)
          exact_mod_cast hh
        have hpos1 : (0 : ℝ) < (H : ℝ) + 1 := by linarith
        have hK : (s : ℝ) / ((H : ℝ) + 1) - 1 ≤ (K : ℝ) := by
          have hx : (s : ℝ) / ((H : ℝ) + 1) < (K : ℝ) + 1 :=
            (div_lt_iff₀ hpos1).mpr (by linarith)
          linarith
        have hHH : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by linarith [hH1]
        have h1 : (s : ℝ) / (2 * (H : ℝ)) ≤ (s : ℝ) / ((H : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hHH
        have h2 : (s : ℝ) / (4 * (H : ℝ)) ≤ (s : ℝ) / (2 * (H : ℝ)) - 1 := by
          have h4 : 1 ≤ (s : ℝ) / (4 * (H : ℝ)) := by
            refine (le_div_iff₀ (by positivity)).mpr ?_
            have hh : (4 * (H : ℝ)) ≤ (s : ℝ) := by exact_mod_cast h
            linarith
          have heq : (s : ℝ) / (2 * (H : ℝ)) = 2 * ((s : ℝ) / (4 * (H : ℝ))) := by ring
          linarith
        linarith
      have hKH : (s : ℝ) / 4 ≤ (K : ℝ) * (H : ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hK4 hHpos.le
        have heq : (s : ℝ) / (4 * (H : ℝ)) * (H : ℝ) = (s : ℝ) / 4 := by
          field_simp
        linarith
      linarith [hA3]
    · have hs4 : (s : ℝ) < 4 * (H : ℝ) := by exact_mod_cast h
      have hKH : (H : ℝ) ≤ (K : ℝ) * (H : ℝ) := by nlinarith
      linarith [hA3]
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogle : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hXle)
  have hlogsq : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogX.le hlogle 2
  have hnX : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h1 : (n : ℝ) ≤ 3 * (X : ℝ) := by
      have hh : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast hh
    have h3 : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 3 * (X : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right h1 (sq_nonneg _)
    refine h3.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogX 2) hlogsq
  calc (1 : ℝ) / 9437184 * (A.card : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
      ≤ (1 : ℝ) / 9437184 * (12 * (K : ℝ) * (H : ℝ)) *
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
        gcongr
    _ ≤ (1 : ℝ) / 9437184 * (12 * (K : ℝ) * (H : ℝ)) *
          (3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
        gcongr
    _ = ((K : ℝ) * (H : ℝ) / 8) * ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2)) := by ring
    _ ≤ (((Finset.range K).biUnion G).card : ℝ) *
          ((X : ℝ) / (32768 * (Real.log (X : ℝ)) ^ 2)) := by
        gcongr
    _ ≤ ∑ k ∈ A, (((Finset.range (k + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (k - p))).card : ℝ) := hsum

end

end Conjectures.Cuts.Task9737d508b14af081cb97420a_aux

theorem Conjectures.Cuts.Task9737d508b14af081cb97420a :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.Icc (x3 - x4) x3 | (4 : ℕ) ≤ x5 ∧ Even x5};     have x4 : ℕ → ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x4 - x5)}.card;     have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x3 x5 x6, (↑(x4 x7) : ℝ);     have x6 : ℕ → ℝ := fun (x6 : ℕ) => (↑x6 : ℝ) / Real.log (↑x6 : ℝ) ^ (2 : ℕ);     ∃ (x7 : ℝ), (0 : ℝ) < x7 ∧ ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → (↑x9 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x10 : ℝ) → (↑x9 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x10 : ℝ) → x7 * (↑(x3 x9 x10).card : ℝ) * x6 x9 ≤ x5 x9 x10 := by
  intro x1 hx1
  obtain ⟨c, hc, N, h⟩ := Conjectures.Cuts.Task9737d508b14af081cb97420a_aux.main_bound
  exact ⟨c, hc, N, fun n t hn htn _ hq => h n hn t htn hq⟩
