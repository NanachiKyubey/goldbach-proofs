import Goldbach.DoubleSieve5LFunction
import Goldbach.DoubleSieve5PerronAuxKernel

/-! Estimates for the three new sides of the Perron rectangle and the
resulting uniform unweighted prefix bound. -/

open Complex DirichletCharacter Finset MeasureTheory Set
open scoped Classical

namespace Goldbach.DS5Perron

noncomputable def centerCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then density q else 0

private theorem norm_centerCoeff_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖centerCoeff χ‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases h : χ = 1
  · rw [centerCoeff, if_pos h, density, Complex.norm_of_nonneg (by positivity), div_le_one hq]
    exact_mod_cast Nat.totient_le q
  · simp [centerCoeff, h]

private theorem norm_kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t u : ℝ} (hu : 0 < u) (z : ℂ) :
    ‖kernel χ t u z‖ = ‖LFunction χ (z - (t : ℂ) * I) - 1‖ * u ^ z.re / ‖z‖ := by
  rw [kernel, _root_.norm_div, _root_.norm_mul, norm_cpow_eq_rpow_re_of_pos hu]

/-- Bounds for the horizontal sides and the left vertical side of the
rectangle. The pointwise input is on those three sides. -/
theorem shifted_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t u a c T A : ℝ} (hu : 1 ≤ u) (ha : 1 / 2 ≤ a) (ha1 : a < 1)
    (hc : 1 < c) (hc2 : c ≤ 2) (hT : |t| < T) (hA : 0 ≤ A)
    (hside : ∀ z : ℂ, a ≤ z.re → z.re ≤ c → |z.im| ≤ T →
      (z.re = a ∨ |z.im| = T) → ‖LFunction χ (z - (t : ℂ) * I) - 1‖ ≤ A) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ y in (-T)..T, kernel χ t u ((c : ℂ) + y * I)) -
        centerCoeff χ * densityPrimitive t u‖ ≤
      4 * A * u ^ a * Real.log (2 * T + 1) + 4 * A * u ^ c / T := by
  have hT0 : 0 < T := (abs_nonneg _).trans_lt hT
  have hu0 : 0 < u := by linarith
  have hac : a ≤ c := by linarith
  have hv : ‖∫ y in (-T)..T, kernel χ t u ((a : ℂ) + y * I)‖ ≤
      4 * A * u ^ a * Real.log (2 * T + 1) := by
    have hcont : Continuous (fun y : ℝ => (2 * A * u ^ a) * (1 / (|y| + 1 / 2))) :=
      continuous_const.mul (continuous_const.div (continuous_abs.add continuous_const)
        (fun y => by positivity))
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun y hy => ?_) (hcont.intervalIntegrable _ _)).trans_eq ?_
    · let z : ℂ := (a : ℂ) + (y : ℂ) * I
      have hre : z.re = a := by simp [z]
      have him : z.im = y := by simp [z]
      have hden : |y| + 1 / 2 ≤ 2 * ‖z‖ := by
        have h1 := abs_im_le_norm z
        have h2 := abs_re_le_norm z
        rw [hre, abs_of_nonneg (by linarith : 0 ≤ a)] at h2
        rw [him] at h1
        linarith
      have hzn : 0 < ‖z‖ := by linarith [abs_nonneg y]
      have hAi := hside z (by rw [hre]) (by rwa [hre]) (by rw [him]; exact abs_le.mpr ⟨hy.1.le, hy.2⟩)
        (.inl hre)
      change ‖kernel χ t u z‖ ≤ _
      rw [norm_kernel χ hu0, hre]
      calc
        _ ≤ (A * u ^ a) / ‖z‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAi (by positivity)) hzn.le
        _ ≤ (2 * A * u ^ a) * (1 / (|y| + 1 / 2)) := by
          rw [mul_one_div, div_le_div_iff₀ hzn (by positivity)]
          calc
            _ ≤ (A * u ^ a) * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hden (by positivity)
            _ = _ := by ring
    · rw [intervalIntegral.integral_const_mul, DSTwist.integral_one_div_abs_add_half T hT0.le]
      ring
  have hh (Y : ℝ) (hY : |Y| = T) :
      ‖∫ x in a..c, kernel χ t u ((x : ℂ) + Y * I)‖ ≤ 2 * A * u ^ c / T := by
    have hh' : ‖∫ x in a..c, kernel χ t u ((x : ℂ) + Y * I)‖ ≤ A * u ^ c / T * |c - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hac] at hx
      let z : ℂ := (x : ℂ) + (Y : ℂ) * I
      have hre : z.re = x := by simp [z]
      have him : z.im = Y := by simp [z]
      have hden : T ≤ ‖z‖ := by simpa [him, hY] using abs_im_le_norm z
      have hAi := hside z (by rw [hre]; exact hx.1.le) (by rw [hre]; exact hx.2)
        (by rw [him, hY]) (.inr (by rw [him, hY]))
      change ‖kernel χ t u z‖ ≤ _
      rw [norm_kernel χ hu0, hre]
      exact div_le_div₀ (by positivity)
        (mul_le_mul hAi (Real.rpow_le_rpow_of_exponent_le hu hx.2) (by positivity) hA) hT0 hden
    refine hh'.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hac)]
    calc
      _ ≤ A * u ^ c / T * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hid := contour_identity χ hu0 (by linarith) ha1 hc hT
  have hc' := DSTwist.contour_rearrange _ _ _ _ (centerCoeff χ * densityPrimitive t u) 0
    (by simpa only [sub_zero, centerCoeff, ite_mul, zero_mul] using hid)
  rw [add_zero] at hc'
  rw [hc']
  refine (DSTwist.norm_inv_two_pi_mul_le _ _ _).trans ?_
  have hb := hh (-T) (by simp [abs_of_pos hT0])
  have ht := hh T (abs_of_pos hT0)
  calc
    _ ≤ (4 * A * u ^ a * Real.log (2 * T + 1)) + (2 * A * u ^ c / T) + (2 * A * u ^ c / T) :=
      add_le_add (add_le_add hv hb) ht
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private theorem prefix_bound_large (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t u : ℝ),
      (q : ℝ) ≤ M → |t| ≤ M → 4 ≤ u → u ≤ M →
      ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
        C * Real.sqrt u * M ^ ε := by
  let κ : ℝ := min (1 / 4) (ε / 4)
  let β : ℝ := ε / 8
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ' : κ ≤ 1 / 4 := min_le_left _ _
  have hκε : κ ≤ ε / 4 := min_le_right _ _
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨B, hB, hSub⟩ := ds5_lfunction_subpower H κ β hκ hκ' hβ
  obtain ⟨Cp, hCp, hPer⟩ := truncated_prefix
  let K : ℝ := (B + 1) * (6 : ℝ) ^ β
  let E : ℝ := 1 + Real.log 7
  let R : ℝ := 1 + 1 / (ε / 4)
  have hK : 0 < K := by dsimp [K]; positivity
  have hE : 0 < E := by dsimp [E]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7)]
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨(1 + 2 * Cp + 12 * K + 4 * K * E) * R ^ 2, by positivity, ?_⟩
  intro M hM q _ χ t u hq ht hu huM
  let a : ℝ := 1 / 2 + κ
  let c : ℝ := 1 + 1 / Real.log u
  let T : ℝ := 3 * M
  let F : ℝ := M ^ (ε / 4)
  let L : ℝ := 1 + Real.log M
  let A : ℝ := K * F
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hF : 1 ≤ F := Real.one_le_rpow hM (by positivity)
  have hLogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : |t| < T := by dsimp [T]; linarith
  have hT0 : 0 < T := (abs_nonneg _).trans_lt hT
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hc : 1 < c := lt_add_of_pos_right _ (one_div_pos.mpr hlog)
  have hc2 : c ≤ 2 := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    have hCu : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu
    dsimp [c]
    linarith [(div_le_one hlog).mpr (h4.trans hCu)]
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hQ_eq : (B + 1) * (6 * M ^ 2) ^ β = A := by
    have hP : (M ^ (2 : ℕ)) ^ β = F := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ M)]
      congr 1
      dsimp [β]
      ring
    rw [Real.mul_rpow (by norm_num) (by positivity), hP]
    dsimp [A, K]
    ring
  have hside (z : ℂ) (hl : a ≤ z.re) (hr : z.re ≤ c) (hi : |z.im| ≤ T)
      (he : z.re = a ∨ |z.im| = T) :
      ‖LFunction χ (z - (t : ℂ) * I) - 1‖ ≤ A := by
    let w : ℂ := z - (t : ℂ) * I
    have hwre : w.re = z.re := by simp [w]
    have hwim : w.im = z.im - t := by simp [w]
    have hp : 1 / 10 ≤ ‖w - 1‖ := by
      rcases he with h | h
      · have hn := abs_re_le_norm (w - 1)
        rw [sub_re, one_re, hwre, h, abs_of_nonpos (by linarith)] at hn
        dsimp [a] at hn
        linarith
      · have hn := abs_im_le_norm (w - 1)
        rw [sub_im, one_im, sub_zero, hwim] at hn
        have hs : |z.im| ≤ |z.im - t| + |t| := by
          simpa only [sub_add_cancel] using abs_add_le (z.im - t) t
        rw [h] at hs
        dsimp [T] at hs
        linarith
    have hscale : (q : ℝ) * (|w.im| + 2) ≤ 6 * M ^ 2 := by
      have hW : |w.im| + 2 ≤ 6 * M := by
        rw [hwim]
        have := abs_sub z.im t
        dsimp [T] at hi
        linarith
      nlinarith [mul_le_mul hq hW (by positivity) (by linarith)]
    have hSub' := hSub q χ w (by rwa [hwre]) (by rw [hwre]; exact hr.trans hc2) (.inr hp)
    have hPr : 1 ≤ (6 * M ^ 2) ^ β := Real.one_le_rpow (by nlinarith) hβ.le
    calc
      ‖LFunction χ w - 1‖ ≤ ‖LFunction χ w‖ + 1 := by
        simpa only [norm_one] using norm_sub_le (LFunction χ w) (1 : ℂ)
      _ ≤ B * (6 * M ^ 2) ^ β + (6 * M ^ 2) ^ β :=
        add_le_add (hSub'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hscale hβ.le) hB.le)) hPr
      _ = A := by rw [← hQ_eq]; ring
  let V : ℂ := (1 / (2 * Real.pi) : ℂ) * (∫ y in (-T)..T, kernel χ t u ((c : ℂ) + y * I))
  have hshift : ‖V - centerCoeff χ * densityPrimitive t u‖ ≤
      4 * A * u ^ a * Real.log (2 * T + 1) + 4 * A * u ^ c / T :=
    shifted_bound χ hu1 ha ha1 hc hc2 hT hA hside
  have hper : ‖prefixSum χ t u - 1 - V‖ ≤ Cp * (u * Real.log u ^ 2 / T + Real.log u) :=
    hPer q χ t u T (by linarith) (by dsimp [T]; linarith)
  have hcU : u ^ c ≤ 3 * u := DSTwist.rpow_one_add_inv_log_le u (by linarith)
  have hUT : u / T ≤ 1 := (div_le_one hT0).mpr (by dsimp [T]; linarith)
  have hHorizontal : 4 * A * u ^ c / T ≤ 12 * K * F := by
    calc
      _ ≤ 4 * A * (3 * u) / T :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcU (by positivity)) hT0.le
      _ = (12 * K * F) * (u / T) := by dsimp [A]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hUT
  have hVerticalPower : u ^ a ≤ Real.sqrt u * F := by
    rw [Real.sqrt_eq_rpow, show a = 1 / 2 + κ by rfl, Real.rpow_add hu0]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow hu0.le huM hκ.le).trans (Real.rpow_le_rpow_of_exponent_le hM hκε))
      (by positivity)
  have hTlog : Real.log (2 * T + 1) ≤ E * L := by
    calc
      _ ≤ Real.log (7 * M) := Real.log_le_log (by positivity) (by dsimp [T]; linarith)
      _ = Real.log 7 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by
        dsimp [E, L]
        nlinarith [mul_nonneg hLogM (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 7))]
  let G : ℝ := Real.sqrt u * F ^ 2 * L ^ 2
  have hsqrt : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu1
  have hF2 : F ≤ F ^ 2 := by nlinarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hG : L ^ 2 ≤ G := by
    calc
      _ ≤ (Real.sqrt u * F ^ 2) * L ^ 2 :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hsqrt (by linarith))
      _ = G := rfl
  have hG1 : 1 ≤ G := (hL.trans hL2).trans hG
  have hGF : F ≤ G := by
    calc
      _ ≤ F ^ 2 := hF2
      _ ≤ Real.sqrt u * F ^ 2 := le_mul_of_one_le_left (by positivity) hsqrt
      _ ≤ G := le_mul_of_one_le_right (by positivity) (hL.trans hL2)
  have hVertical : 4 * A * u ^ a * Real.log (2 * T + 1) ≤ (4 * K * E) * G := by
    have hTlog0 := Real.log_nonneg (show 1 ≤ 2 * T + 1 by linarith)
    calc
      _ ≤ 4 * A * (Real.sqrt u * F) * (E * L) := by gcongr
      _ = (4 * K * E) * (Real.sqrt u * F ^ 2 * L) := by dsimp [A]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hper' : Cp * (u * Real.log u ^ 2 / T + Real.log u) ≤ (2 * Cp) * G := by
    have huL : Real.log u ≤ L := by
      have := Real.log_le_log hu0 huM
      dsimp [L]
      linarith
    have huL2 : Real.log u ^ 2 ≤ L ^ 2 := by gcongr
    have hUT' : u * Real.log u ^ 2 / T ≤ L ^ 2 := calc
      _ = Real.log u ^ 2 * (u / T) := by ring
      _ ≤ Real.log u ^ 2 := mul_le_of_le_one_right (by positivity) hUT
      _ ≤ _ := huL2
    nlinarith [mul_le_mul_of_nonneg_left hUT' hCp.le,
      mul_le_mul_of_nonneg_left (huL.trans (hL2.trans hG)) hCp.le,
      mul_le_mul_of_nonneg_left hG hCp.le]
  have hlogloss : L ≤ R * F := by
    have h := Real.log_le_rpow_div (x := M) (ε := ε / 4) (by linarith) (by positivity)
    dsimp [L, R, F] at *
    rw [add_mul, one_mul, one_div_mul_eq_div]
    linarith
  have hGfinal : G ≤ R ^ 2 * (Real.sqrt u * M ^ ε) := by
    have hpow : F ^ 2 * F ^ 2 = M ^ ε := by
      rw [← pow_add]
      dsimp [F]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ M)]
      congr 1
      push_cast
      ring
    calc
      G ≤ Real.sqrt u * F ^ 2 * (R * F) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlogloss 2) (by positivity)
      _ = R ^ 2 * (Real.sqrt u * (F ^ 2 * F ^ 2)) := by ring
      _ = _ := by rw [hpow]
  calc
    ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
        ‖prefixSum χ t u - 1 - V‖ + ‖V - centerCoeff χ * densityPrimitive t u‖ + 1 := by
      rw [show prefixSum χ t u - centerCoeff χ * densityPrimitive t u =
        (prefixSum χ t u - 1 - V) + (V - centerCoeff χ * densityPrimitive t u) + 1 by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by simp))
    _ ≤ (1 + 2 * Cp + 12 * K + 4 * K * E) * G := by
      have h := add_le_add (add_le_add (hper.trans hper')
        (hshift.trans (add_le_add hVertical (hHorizontal.trans
          (mul_le_mul_of_nonneg_left hGF (by positivity)))))) hG1
      exact h.trans_eq (by ring)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hGfinal (show 0 ≤ 1 + 2 * Cp + 12 * K + 4 * K * E by positivity)
      exact h.trans_eq (by ring)

theorem norm_densityPrimitive_le {t u : ℝ} (hu : 0 < u) : ‖densityPrimitive t u‖ ≤ u := by
  have hre : (1 + (t : ℂ) * I).re = 1 := by simp
  have hden : 1 ≤ ‖1 + (t : ℂ) * I‖ := by simpa only [hre, abs_one] using abs_re_le_norm (1 + (t : ℂ) * I)
  rw [densityPrimitive, _root_.norm_div, norm_cpow_eq_rpow_re_of_pos hu, hre, Real.rpow_one]
  exact div_le_self hu.le hden

/-- Uniform unweighted prefix discrepancy with a common size bound for the
modulus, endpoint and Mellin height. -/
theorem prefix_bound (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 1 ≤ M → ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (t u : ℝ),
      (q : ℝ) ≤ M → |t| ≤ M → 1 / 2 ≤ u → u ≤ M →
      ‖prefixSum χ t u - centerCoeff χ * densityPrimitive t u‖ ≤
        C * Real.sqrt u * M ^ ε := by
  obtain ⟨C, hC, hLarge⟩ := prefix_bound_large H hε
  refine ⟨C + 16, by positivity, fun M hM q _ χ t u hq ht hu huM => ?_⟩
  have hu0 : 0 < u := by linarith
  by_cases h : 4 ≤ u
  · exact (hLarge M hM q χ t u hq ht h huM).trans (by gcongr; linarith)
  · have hpre : ‖prefixSum χ t u‖ ≤ u := calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [_root_.norm_mul, norm_powerTwist (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1), mul_one]
        exact χ.norm_le_one _
      _ = (⌊u⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ _ := Nat.floor_le hu0.le
    have hmain : ‖centerCoeff χ * densityPrimitive t u‖ ≤ u := by
      rw [_root_.norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_centerCoeff_le_one χ) |>.trans
        (norm_densityPrimitive_le hu0)
    have hS : 1 / 2 ≤ Real.sqrt u := by
      apply Real.le_sqrt (by norm_num) hu0.le |>.mpr
      linarith
    have hM' : 1 ≤ M ^ ε := Real.one_le_rpow hM hε.le
    calc
      _ ≤ u + u := (norm_sub_le _ _).trans (add_le_add hpre hmain)
      _ ≤ 16 * Real.sqrt u := by linarith
      _ ≤ 16 * Real.sqrt u * M ^ ε := le_mul_of_one_le_right (by positivity) hM'
      _ ≤ _ := by gcongr; linarith

end Goldbach.DS5Perron
