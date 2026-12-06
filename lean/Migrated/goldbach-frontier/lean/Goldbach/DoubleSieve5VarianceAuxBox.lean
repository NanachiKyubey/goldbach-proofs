import Goldbach.DoubleSieve5Defs
import Goldbach.DoubleSieve3BoxRange

/-!
Prime-box windows through degree seven. The Mellin product estimates in
`DoubleSieveBoxMellin` already allow arbitrary lists. The only degree
restriction in the log-window proof comes from fitting its support into
the Fourier period. For degree seven, the width is at most
`7 * log 2 + 5 + 1 < 4 * π`.
-/

namespace Goldbach.DS5Variance

open Finset MeasureTheory DSBox

noncomputable section

variable {q : ℕ} [NeZero q]

theorem box_energy_seven {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (χ : DirichletCharacter ℂ q)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 7) {A amax T₀ Lg : ℝ} (hA : 1 ≤ A)
    (hT₀ : 1 ≤ T₀)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * q * amax * (T₀ + 2)) ≤ Lg) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 5) :
    Integrable (fun y => ‖win (fun y => Wbox χ l (Real.exp y)) θ y‖ ^ 2) ∧
    ∫ y, ‖win (fun y => Wbox χ l (Real.exp y)) θ y‖ ^ 2 ≤
      θ * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) * aprod l) +
      θ ^ 2 * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) *
        (if χ = 1 then aprod l ^ 2 / A else 0)) +
      3 * (2 * 21 ^ l.length * aprod l) ^ 2 / T₀ := by
  have hl2 : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 := fun e he => ⟨(hl e he).1, (hl e he).2.1⟩
  have hl3 : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 :=
    fun e he => ⟨(hl e he).1, (hl e he).2.1, (hl e he).2.2.1⟩
  obtain ⟨B, hB⟩ := tame_WboxL χ hl2 hχ
  refine ⟨hB.sq_integrable_win hθ, ?_⟩
  have hpi := Real.pi_gt_three
  have hlog2 : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have hlo := lo1_sub_lo0_le (l := l) fun e he =>
    ⟨by linarith [(hl e he).1], (hl e he).2.1, (hl e he).2.2.1⟩
  have hlen' : (l.length : ℝ) ≤ 7 := by exact_mod_cast hlen
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlo' : lo1 l - lo0 l ≤ 49 / 10 := by
    calc lo1 l - lo0 l ≤ l.length * Real.log 2 := hlo
      _ ≤ 7 * (7 / 10) := mul_le_mul hlen' hlog2 hlog20 (by norm_num)
      _ = 49 / 10 := by norm_num
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  set E : ℝ := 44 * ((9 * K + 5) * Lg ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hA0 : 0 < A := by linarith
  refine win_sq_integral_le hB hθ (by linarith) (by linarith) (D := Dbox χ l)
    (fun ξ => wtr_WboxL χ hl2 hχ hθ ξ) (by positivity)
    (by split_ifs <;> positivity) (by positivity) hT₀ (fun ξ hξ => ?_) (fun ξ => ?_)
  · have h := norm_Dbox_le hK hT χ hne hA hl hχ hLg hξ
    rw [← hE] at h
    have hr : 0 < 1 + |ξ| := by positivity
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    refine hsq.trans ?_
    rw [mul_pow, ← pow_mul, mul_comm l.length 2]
    have hE2 : 0 ≤ E ^ (2 * l.length) := by positivity
    by_cases h1 : χ = 1
    · rw [if_pos h1, if_pos h1]
      have hs : Real.sqrt (aprod l) ^ 2 = aprod l := Real.sq_sqrt hPi0
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA0.le
      have hsA0 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
      have e2 : ((1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 = aprod l ^ 2 / A / (1 + |ξ|) ^ 2 := by
        rw [div_pow, mul_pow, hsA, inv_pow]
        field_simp
      have h2 : (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 ≤
          2 * aprod l + 2 * (aprod l ^ 2 / A / (1 + |ξ|) ^ 2) := by
        have h3 : (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 ≤
            2 * Real.sqrt (aprod l) ^ 2 + 2 * ((1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (aprod l) - (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A)]
        rw [hs, e2] at h3
        exact h3
      calc E ^ (2 * l.length) * (Real.sqrt (aprod l) + (1 + |ξ|)⁻¹ * aprod l / Real.sqrt A) ^ 2
          ≤ E ^ (2 * l.length) * (2 * aprod l + 2 * (aprod l ^ 2 / A / (1 + |ξ|) ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 hE2
        _ = 2 * E ^ (2 * l.length) * aprod l +
              2 * E ^ (2 * l.length) * (aprod l ^ 2 / A) / (1 + |ξ|) ^ 2 := by ring
    · rw [if_neg h1, if_neg h1, add_zero, mul_zero, zero_div, add_zero, Real.sq_sqrt hPi0]
      nlinarith [mul_nonneg hE2 hPi0]
  · have h := norm_Dbox_le_triv χ hl3 hχ ξ
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem range_arith_seven {X h Y Pi Z G T₀ lam io : ℝ} (hX : 1 ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X)
    (hY1 : X / 16 ≤ Y) (hY2 : Y ≤ 11 * X) (hPi0 : 0 ≤ Pi) (hPi : Pi ≤ 4 * X) (hZ : 2 ≤ Z)
    (hG : 0 ≤ G) (hT₀ : T₀ = X ^ 3) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 292) (hio0 : 0 ≤ io) :
    16 * (2 * Y + h) ^ 2 / Y *
        (2 * G * Pi * (2 * h / Y) + 2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2 +
          3 * (2 * 21 ^ 7 * Pi) ^ 2 / T₀) + 2 * Y * lam ≤
      (82944 * G + 10948608 * 21 ^ 14 + 6424) * (X * h) +
        21233664 * G * (io * (X * h ^ 2 / Z)) := by
  have hX0 : 0 < X := by linarith
  have hh0 : 0 < h := by linarith
  have hY0 : 0 < Y := by linarith [div_pos hX0 (by norm_num : (0 : ℝ) < 16)]
  have hZ0 : 0 < Z := by linarith
  have h16 : h ≤ 16 * Y := by linarith
  have hXY : X ≤ 16 * Y := by linarith
  have hXh : 1 ≤ X * h := by nlinarith
  subst hT₀
  -- the prefactor
  have key1 : 16 * (2 * Y + h) ^ 2 / Y ≤ 5184 * Y := by
    rw [div_le_iff₀ hY0]
    nlinarith
  set M : ℝ := 2 * G * Pi * (2 * h / Y) + 2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2 +
      3 * (2 * 21 ^ 7 * Pi) ^ 2 / X ^ 3 with hM
  have hM0 : 0 ≤ M := by positivity
  have step1 : 16 * (2 * Y + h) ^ 2 / Y * M ≤ 5184 * Y * M := mul_le_mul_of_nonneg_right key1 hM0
  -- the three terms
  have t1 : 5184 * Y * (2 * G * Pi * (2 * h / Y)) ≤ 82944 * G * (X * h) := by
    have e : 5184 * Y * (2 * G * Pi * (2 * h / Y)) = 20736 * (G * h) * Pi := by
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hPi (show 0 ≤ 20736 * (G * h) by positivity)
    linarith
  have t2 : 5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) ≤
      21233664 * G * (io * (X * h ^ 2 / Z)) := by
    have e : 5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) =
        82944 * (G * io * h ^ 2 / Z) * (Pi ^ 2 / Y) := by
      field_simp
      ring
    have e2 : 21233664 * G * (io * (X * h ^ 2 / Z)) = 82944 * (G * io * h ^ 2 / Z) * (256 * X) := by
      field_simp
      ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ hY0]
    have hPi2 : Pi ^ 2 ≤ (4 * X) ^ 2 := pow_le_pow_left₀ hPi0 hPi 2
    nlinarith
  have t3 : 5184 * Y * (3 * (2 * 21 ^ 7 * Pi) ^ 2 / X ^ 3) ≤ 10948608 * 21 ^ 14 * (X * h) := by
    have e : 5184 * Y * (3 * (2 * 21 ^ 7 * Pi) ^ 2 / X ^ 3) =
        62208 * 21 ^ 14 * (Y * Pi ^ 2 / X ^ 3) := by
      field_simp
      ring
    rw [e]
    have hfrac : Y * Pi ^ 2 / X ^ 3 ≤ 176 := by
      rw [div_le_iff₀ (by positivity)]
      have hPi2 : Pi ^ 2 ≤ (4 * X) ^ 2 := pow_le_pow_left₀ hPi0 hPi 2
      calc Y * Pi ^ 2 ≤ (11 * X) * (4 * X) ^ 2 :=
            mul_le_mul hY2 hPi2 (by positivity) (by positivity)
        _ = 176 * X ^ 3 := by ring
    calc 62208 * 21 ^ 14 * (Y * Pi ^ 2 / X ^ 3) ≤ 62208 * 21 ^ 14 * 176 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 10948608 * 21 ^ 14 * 1 := by ring
      _ ≤ 10948608 * 21 ^ 14 * (X * h) := mul_le_mul_of_nonneg_left hXh (by positivity)
  have t4 : 2 * Y * lam ≤ 6424 * (X * h) := by
    calc 2 * Y * lam ≤ 2 * (11 * X) * 292 :=
          mul_le_mul (by linarith) hlam hlam0 (by positivity)
      _ = 6424 * (X * 1) := by ring
      _ ≤ 6424 * (X * h) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hh1 hX0.le
  have hsplit : 5184 * Y * M = 5184 * Y * (2 * G * Pi * (2 * h / Y)) +
      5184 * Y * (2 * G * (io * (Pi ^ 2 / (Z / 2))) * (2 * h / Y) ^ 2) +
      5184 * Y * (3 * (2 * 21 ^ 7 * Pi) ^ 2 / X ^ 3) := by
    rw [hM]
    ring
  linarith

theorem final_arith_seven {g Lp U V : ℝ} (hg : 0 ≤ g) (hLp : 1 ≤ Lp) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (82944 * (g * Lp) + 10948608 * 21 ^ 14 + 6424) * U + 21233664 * (g * Lp) * V ≤
      (21233664 * g + 10948608 * 21 ^ 14 + 6424) * Lp * (U + V) := by
  have hLp0 : 0 ≤ Lp := by linarith
  have p1 : 0 ≤ g * Lp * U := mul_nonneg (mul_nonneg hg hLp0) hU
  have p2 : 0 ≤ (Lp - 1) * U := mul_nonneg (by linarith) hU
  have p3 : 0 ≤ Lp * V := mul_nonneg hLp0 hV
  have hc3 : (0 : ℝ) ≤ 10948608 * 21 ^ 14 + 6424 := by norm_num
  have key : (21233664 * g + 10948608 * 21 ^ 14 + 6424) * Lp * (U + V) -
      ((82944 * (g * Lp) + 10948608 * 21 ^ 14 + 6424) * U + 21233664 * (g * Lp) * V) =
      21150720 * (g * Lp * U) + (10948608 * 21 ^ 14 + 6424) * ((Lp - 1) * U) +
        (10948608 * 21 ^ 14 + 6424) * (Lp * V) := by ring
  rw [← sub_nonneg, key]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) p1) (mul_nonneg hc3 p2))
    (mul_nonneg hc3 p3)

private def windowConstant (K : ℝ) : ℝ :=
  21233664 * (2156 * (9 * K + 5)) ^ 14 + 10948608 * 21 ^ 14 + 6424

private theorem windowConstant_pos (K : ℝ) : 0 < windowConstant K := by
  unfold windowConstant
  positivity

private theorem lambda_seven_le : ((1 / Real.log 2) ^ 7) ^ 2 ≤ 292 := by
  have hlog := DSBox.log_two_ge
  have h : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc ((1 / Real.log 2) ^ 7) ^ 2 = (1 / Real.log 2) ^ 14 := by ring
    _ ≤ (3 / 2) ^ 14 := pow_le_pow_left₀ (by positivity) h 14
    _ ≤ 292 := by norm_num

private theorem box_log_le {X d : ℕ} [NeZero d] (hX : 3 ≤ X) (hd : d ≤ X) :
    Real.log (4 * d * (4 * x X) * (x X ^ 3 + 2)) ≤ 7 * L X := by
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hprod : 0 < 4 * (d : ℝ) * x X * (x X ^ 3 + 2) := by positivity
  rw [show 4 * (d : ℝ) * (4 * x X) * (x X ^ 3 + 2) =
    4 * (4 * (d : ℝ) * x X * (x X ^ 3 + 2)) by ring,
    Real.log_mul (by norm_num) hprod.ne']
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hlog2 : Real.log 2 ≤ L X := by
    unfold L
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ 2 * x X)]
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num
  linarith [DSBox.bigLog_le_L hX hd]

variable {d : ℕ} [NeZero d]

/-- The energy bound of `box_energy` for a box of `n ≤ 7` intervals is at most the one for seven. -/
theorem energy_le_seven {E P Qc T₀ θ : ℝ} {n : ℕ} (hn : n ≤ 7) (hE : 1 ≤ E) (hP : 0 ≤ P)
    (hQ : 0 ≤ Qc) (hT₀ : 0 < T₀) (hθ : 0 ≤ θ) :
    θ * (2 * E ^ (2 * n) * P) + θ ^ 2 * (2 * E ^ (2 * n) * Qc) + 3 * (2 * 21 ^ n * P) ^ 2 / T₀ ≤
      2 * E ^ 14 * P * θ + 2 * E ^ 14 * Qc * θ ^ 2 + 3 * (2 * 21 ^ 7 * P) ^ 2 / T₀ := by
  have hE2 : E ^ (2 * n) ≤ E ^ 14 := pow_le_pow_right₀ hE (by omega)
  have h21 : (21 : ℝ) ^ n ≤ 21 ^ 7 := pow_le_pow_right₀ (by norm_num) hn
  have t1 : θ * (2 * E ^ (2 * n) * P) ≤ 2 * E ^ 14 * P * θ := by
    have := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hP hθ)
    nlinarith
  have t2 : θ ^ 2 * (2 * E ^ (2 * n) * Qc) ≤ 2 * E ^ 14 * Qc * θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hQ (sq_nonneg θ))
    nlinarith
  have t3 : 3 * (2 * 21 ^ n * P) ^ 2 / T₀ ≤ 3 * (2 * 21 ^ 7 * P) ^ 2 / T₀ := by
    apply div_le_div_of_nonneg_right _ hT₀.le
    have h1 : 2 * (21 : ℝ) ^ n * P ≤ 2 * 21 ^ 7 * P := by
      have := mul_le_mul_of_nonneg_right h21 hP
      linarith
    have h0 : 0 ≤ 2 * (21 : ℝ) ^ n * P := by positivity
    have := pow_le_pow_left₀ h0 h1 2
    linarith
  linarith

/-- **Steps 2–4** (`DSBox.dyadic_range`) for a box of at most five dyadic intervals and the
windows starting in `[Y, 2Y)`, with the bound of seven intervals. -/
theorem dyadic_range_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (χ : DirichletCharacter ℂ d)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 7) {A amax T₀ Lg : ℝ} (hA : 1 ≤ A)
    (hT₀ : 1 ≤ T₀)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * d * amax * (T₀ + 2)) ≤ Lg)
    {Y h : ℕ} (hY : 1 ≤ Y) (hh : 1 ≤ h) (hhY : h ≤ 16 * Y) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤
      16 * (2 * (Y : ℝ) + h) ^ 2 / Y *
        (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 14 * aprod l * (2 * (h : ℝ) / Y) +
          2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 14 * (if χ = 1 then aprod l ^ 2 / A else 0) *
            (2 * (h : ℝ) / Y) ^ 2 +
          3 * (2 * 21 ^ 7 * aprod l) ^ 2 / T₀) +
        2 * Y * ((1 / Real.log 2) ^ 7) ^ 2 := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hv : χ = 1 → ∀ e ∈ l, 1 < e.1 ∧ e.1 ≤ e.2 :=
    fun h1 e he => ⟨by linarith [hχ h1 e he], (hl e he).2.1⟩
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  -- `Lg ≥ 1`, so the constant of `box_energy` is at least `1`
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil l hne
  have hamax : 1 ≤ amax := (hl e₀ he₀).1.trans (hl e₀ he₀).2.2.2.2
  have hd1 : (1 : ℝ) ≤ d := by
    have : d ≠ 0 := NeZero.ne d
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have h12 : (12 : ℝ) ≤ 4 * d * amax * (T₀ + 2) := by
    have h1 : (4 : ℝ) ≤ 4 * d := by linarith
    have h2 : (4 : ℝ) ≤ 4 * d * amax := by nlinarith
    nlinarith
  have hLg1 : 1 ≤ Lg := by
    have hlog : (1 : ℝ) ≤ Real.log 12 := by
      have h4 : Real.log 4 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
      have h4' : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have := log_two_ge
      linarith
    have := Real.log_le_log (by norm_num) h12
    linarith
  have hE1 : 1 ≤ 44 * ((9 * K + 5) * Lg ^ 2) := by
    have h1 : 1 ≤ Lg ^ 2 := one_le_pow₀ hLg1
    nlinarith
  have hcomp : ∀ s : ℕ, ∀ x : ℝ, (s : ℝ) ≤ x → x < (s : ℝ) + 1 →
      ‖(Wbox χ l ((s : ℝ) + h) - Wbox χ l s) - (Wbox χ l (x + h) - Wbox χ l x)‖ ≤
        (1 / Real.log 2) ^ 7 := by
    intro s x hx1 hx2
    have := Wbox_comp χ hne (fun h1 e he => ⟨hχ h1 e he, (hl e he).2.1, (hl e he).2.2.1⟩) s h
      hx1 hx2
    exact this.trans (pow_le_pow_right₀ DS3Box.one_le_inv_log_two hlen)
  -- the largest ratio
  have hθmax : Real.log (1 + 2 * (h : ℝ) / Y) ≤ 5 := by
    have h1 : 2 * (h : ℝ) / Y ≤ 32 := by
      rw [div_le_iff₀ hY0]
      have : (h : ℝ) ≤ 16 * Y := by exact_mod_cast hhY
      linarith
    have h2 : Real.log (1 + 2 * (h : ℝ) / Y) ≤ Real.log 64 :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have hQ : 0 ≤ (if χ = 1 then aprod l ^ 2 / A else 0) := by
    split_ifs <;> positivity
  have hpipe := window_pipeline (W := Wbox χ l) (measurable_Wbox χ hv) (norm_Wbox_le χ hv)
    hY hh (Lip := (1 / Real.log 2) ^ 7)
    (Q₁ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 14 * aprod l)
    (Q₂ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 14 * (if χ = 1 then aprod l ^ 2 / A else 0))
    (Q₃ := 3 * (2 * 21 ^ 7 * aprod l) ^ 2 / T₀) (by positivity) (by positivity) hcomp
    (fun θ hθ hθle => by
      have hb := box_energy_seven hK hT χ hne hlen hA hT₀ hl hχ hLg hθ.le (hθle.trans hθmax)
      exact ⟨hb.1, hb.2.trans (energy_le_seven hlen hE1 hPi0 hQ (by linarith) hθ.le)⟩)
  exact hpipe

/-- `DSBox.box_range_bound` for at most seven intervals and a general roughness `Z ≥ 2`. -/
theorem box_range_bound_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h)
    (hhX : h ≤ X) {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 7)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ Z / 2 ≤ e.1 ∧ e.1 ≤ 4 * x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hPi : aprod l ≤ 4 * x X) {Y : ℕ} (hY1 : 1 ≤ Y)
    (hYlo : x X ≤ 16 * (Y : ℝ)) (hYhi : (Y : ℝ) ≤ 11 * x X) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤ windowConstant K * L X ^ 28 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by
  have hx3 : (3 : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hX
  have hL1 := one_le_L X (by omega)
  have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hhXr : (h : ℝ) ≤ x X := by
    unfold x
    exact_mod_cast hhX
  have hhY : h ≤ 16 * Y := by
    have : (h : ℝ) ≤ 16 * (Y : ℝ) := hhXr.trans hYlo
    exact_mod_cast this
  have hT₀ : (1 : ℝ) ≤ x X ^ 3 := one_le_pow₀ (by linarith)
  have hPi0 : 0 ≤ aprod l := aprod_nonneg fun e he => by linarith [(hl e he).1]
  have hdy := dyadic_range_le hK hT χ hne hlen (A := Z / 2) (amax := 4 * x X)
    (T₀ := x X ^ 3) (Lg := 7 * L X) (by linarith) hT₀ hl hχ (box_log_le hX hd) hY1 hh1 hhY
  have hGeq : (44 * ((9 * K + 5) * (7 * L X) ^ 2)) ^ 14 =
      (2156 * (9 * K + 5)) ^ 14 * L X ^ 28 := by ring
  have hg0 : (0 : ℝ) ≤ (2156 * (9 * K + 5)) ^ 14 := by positivity
  have hLp1 : (1 : ℝ) ≤ L X ^ 28 := one_le_pow₀ hL1
  have hG0 : (0 : ℝ) ≤ (2156 * (9 * K + 5)) ^ 14 * L X ^ 28 := by positivity
  have hU0 : (0 : ℝ) ≤ x X * (h : ℝ) := by positivity
  rw [hGeq] at hdy
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hdy
    rw [if_pos h1]
    have har := range_arith_seven (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := Z) (G := (2156 * (9 * K + 5)) ^ 14 * L X ^ 28) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 7) ^ 2) (io := 1) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lambda_seven_le (by norm_num)
    rw [one_mul, one_mul] at har
    refine hdy.trans (har.trans ?_)
    have hV0 : (0 : ℝ) ≤ x X * (h : ℝ) ^ 2 / Z := by
      have : (0 : ℝ) < Z := by linarith
      positivity
    exact final_arith_seven hg0 hLp1 hU0 hV0
  · rw [if_neg h1] at hdy
    rw [if_neg h1]
    have har := range_arith_seven (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := Z) (G := (2156 * (9 * K + 5)) ^ 14 * L X ^ 28) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 7) ^ 2) (io := 0) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lambda_seven_le le_rfl
    rw [zero_mul, zero_mul] at har
    refine hdy.trans (har.trans ?_)
    exact final_arith_seven hg0 hLp1 hU0 le_rfl

/-- The bound of one window of length `h` is monotone in `h`. -/
theorem window_bound_mono {X : ℕ} {Z c : ℝ} (hZ : 0 < Z) (hc : 0 ≤ c) (χ : DirichletCharacter ℂ d)
    {h₁ h₂ : ℝ} (h0 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) :
    c * (x X * h₁ + (if χ = 1 then x X * h₁ ^ 2 / Z else 0)) ≤
      c * (x X * h₂ + (if χ = 1 then x X * h₂ ^ 2 / Z else 0)) := by
  have hx0 : (0 : ℝ) ≤ x X := by
    unfold x
    positivity
  apply mul_le_mul_of_nonneg_left _ hc
  apply add_le_add (mul_le_mul_of_nonneg_left h12 hx0)
  split_ifs
  · apply div_le_div_of_nonneg_right _ hZ.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h12 2) hx0
  · exact le_rfl

/-- `DSBox.dyadic_box_bound` for a box of two to seven dyadic intervals, all windows. -/
theorem dyadic_box_bound_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h)
    (hhX : h ≤ X) {l : List (ℝ × ℝ)} (hlen2 : 2 ≤ l.length) (hlen : l.length ≤ 7)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ Z / 2 ≤ e.1 ∧ e.1 ≤ 4 * x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) :
    Var χ l (Finset.Icc (X / 8) (3 * X)) h ≤ 7 * (windowConstant K * L X ^ 28 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))) := by
  have hne : l ≠ [] := by
    intro h0
    rw [h0] at hlen2
    simp at hlen2
  set R : ℝ := windowConstant K * L X ^ 28 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) with hR
  have hCK := windowConstant_pos K
  have hL1 := one_le_L X (by omega)
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hx0 : (0 : ℝ) ≤ x X := by
    unfold x
    positivity
  have hR0 : 0 ≤ R := by
    rw [hR]
    have : (0 : ℝ) ≤ (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0) := by
      split_ifs <;> positivity
    positivity
  have hle : ∀ e ∈ l, e.1 ≤ e.2 := fun e he => (hl e he).2.1
  by_cases hPi : aprod l ≤ 4 * x X
  · set Y₀ : ℕ := max 1 (X / 8) with hY₀
    have hY₀1 : 1 ≤ Y₀ := le_max_left _ _
    have hY₀2 : X / 8 ≤ Y₀ := le_max_right _ _
    have hY₀3 : 32 * Y₀ ≤ 11 * X := by
      rw [hY₀]
      rcases le_total 1 (X / 8) with h8 | h8
      · rw [max_eq_right h8]
        omega
      · rw [max_eq_left h8]
        omega
    have hXY : X < 16 * Y₀ := by omega
    have hrange : ∀ Y : ℕ, Y₀ ≤ Y → Y ≤ 32 * Y₀ → Var χ l (Finset.Ico Y (2 * Y)) h ≤ R := by
      intro Y hY1 hY2
      refine box_range_bound_le hK hT hZ2 χ hX hd hh1 hhX hne hlen hl hχ hPi (by omega) ?_ ?_
      · unfold x
        exact_mod_cast (by omega : X ≤ 16 * Y)
      · unfold x
        exact_mod_cast (by omega : Y ≤ 11 * X)
    have hcons : ∀ a b c : ℕ, a ≤ b → b ≤ c →
        Var χ l (Finset.Ico a c) h = Var χ l (Finset.Ico a b) h + Var χ l (Finset.Ico b c) h :=
      fun a b c hab hbc => (Finset.sum_Ico_consecutive _ hab hbc).symm
    have h6 : Var χ l (Finset.Ico Y₀ (64 * Y₀)) h ≤ 6 * R := by
      have e64 : 64 * Y₀ = 2 * (2 * (2 * (2 * (2 * (2 * Y₀))))) := by ring
      rw [e64, hcons Y₀ (2 * Y₀) _ (by omega) (by omega),
        hcons (2 * Y₀) (2 * (2 * Y₀)) _ (by omega) (by omega),
        hcons (2 * (2 * Y₀)) (2 * (2 * (2 * Y₀))) _ (by omega) (by omega),
        hcons (2 * (2 * (2 * Y₀))) (2 * (2 * (2 * (2 * Y₀)))) _ (by omega) (by omega),
        hcons (2 * (2 * (2 * (2 * Y₀)))) (2 * (2 * (2 * (2 * (2 * Y₀))))) _ (by omega) (by omega)]
      have r0 := hrange Y₀ le_rfl (by omega)
      have r1 := hrange (2 * Y₀) (by omega) (by omega)
      have r2 := hrange (2 * (2 * Y₀)) (by omega) (by omega)
      have r3 := hrange (2 * (2 * (2 * Y₀))) (by omega) (by omega)
      have r4 := hrange (2 * (2 * (2 * (2 * Y₀)))) (by omega) (by omega)
      have r5 := hrange (2 * (2 * (2 * (2 * (2 * Y₀))))) (by omega) (by omega)
      linarith
    by_cases hX8 : 1 ≤ X / 8
    · have hsub : Finset.Icc (X / 8) (3 * X) ⊆ Finset.Ico Y₀ (64 * Y₀) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_Ico]
        omega
      calc Var χ l (Finset.Icc (X / 8) (3 * X)) h ≤ Var χ l (Finset.Ico Y₀ (64 * Y₀)) h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 6 * R := h6
        _ ≤ 7 * R := by linarith
    · have hX7 : X < 8 := by omega
      have hY₀e : Y₀ = 1 := max_eq_left (by omega)
      have hsub : Finset.Icc (X / 8) (3 * X) ⊆ insert 0 (Finset.Ico Y₀ (64 * Y₀)) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        rw [Finset.mem_insert, Finset.mem_Ico]
        omega
      have h4 : (4 : ℝ) ≤ 2 ^ l.length := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ l.length := pow_le_pow_right₀ (by norm_num) hlen2
      have hW0 : Wbox χ l ((0 : ℕ) : ℝ) = 0 :=
        Wbox_eq_zero_of_lt_pow χ hle hχ (by push_cast; linarith)
      have hW1 : Wbox χ l ((1 : ℕ) : ℝ) = 0 :=
        Wbox_eq_zero_of_lt_pow χ hle hχ (by push_cast; linarith)
      -- the window starting at `0` is the window of length `h - 1` starting at `1`
      have h0 : ‖Wbox χ l (((0 : ℕ) : ℝ) + h) - Wbox χ l ((0 : ℕ) : ℝ)‖ ^ 2 ≤ R := by
        rcases Nat.lt_or_ge h 2 with hh2 | hh2
        · have hh : h = 1 := by omega
          have e : ((0 : ℕ) : ℝ) + h = ((1 : ℕ) : ℝ) := by
            rw [hh]
            push_cast
            ring
          rw [e, hW0, hW1, sub_zero, norm_zero]
          simpa using hR0
        · have hb := box_range_bound_le hK hT hZ2 χ hX hd (h := h - 1) (by omega) (by omega)
            hne hlen hl hχ hPi (Y := 1) le_rfl
            (by unfold x; exact_mod_cast (by omega : X ≤ 16 * 1))
            (by unfold x; exact_mod_cast (by omega : 1 ≤ 11 * X))
          have hI : Finset.Ico 1 (2 * 1) = {1} := by
            ext s
            simp only [Finset.mem_Ico, Finset.mem_singleton]
            omega
          have hV : Var χ l (Finset.Ico 1 (2 * 1)) (h - 1) =
              ‖Wbox χ l (((0 : ℕ) : ℝ) + h) - Wbox χ l ((0 : ℕ) : ℝ)‖ ^ 2 := by
            unfold Var
            rw [hI, Finset.sum_singleton, hW0, hW1]
            have e : ((1 : ℕ) : ℝ) + ((h - 1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) + h := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [e]
          rw [← hV]
          refine hb.trans ?_
          have hcast : ((h - 1 : ℕ) : ℝ) ≤ h := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            linarith
          exact window_bound_mono hZ0 (by positivity) χ (Nat.cast_nonneg _) hcast
      have hnot : (0 : ℕ) ∉ Finset.Ico Y₀ (64 * Y₀) := by
        rw [Finset.mem_Ico]
        omega
      calc Var χ l (Finset.Icc (X / 8) (3 * X)) h
          ≤ Var χ l (insert 0 (Finset.Ico Y₀ (64 * Y₀))) h :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ‖Wbox χ l (((0 : ℕ) : ℝ) + h) - Wbox χ l ((0 : ℕ) : ℝ)‖ ^ 2 +
              Var χ l (Finset.Ico Y₀ (64 * Y₀)) h := by
            unfold Var
            rw [Finset.sum_insert hnot]
        _ ≤ 7 * R := by linarith
  · have hpos : ∀ e ∈ l, 0 < e.1 ∧ e.1 ≤ e.2 :=
      fun e he => ⟨by linarith [(hl e he).1], (hl e he).2.1⟩
    have hzero : Var χ l (Finset.Icc (X / 8) (3 * X)) h = 0 := by
      unfold Var
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs2 : s ≤ 3 * X := (Finset.mem_Icc.mp hs).2
      have b1 : (s : ℝ) + h ≤ 4 * x X := by
        unfold x
        exact_mod_cast (by omega : s + h ≤ 4 * X)
      have b2 : (s : ℝ) ≤ 4 * x X := by
        have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        linarith
      rw [Wbox_eq_zero_of_lt χ hpos (by linarith [not_le.mp hPi]),
        Wbox_eq_zero_of_lt χ hpos (by linarith [not_le.mp hPi])]
      simp
    rw [hzero]
    linarith


private theorem endpoint_le_aprod {l : List (ℝ × ℝ)} (hl : ∀ a ∈ l, 1 ≤ a.1) :
    ∀ a ∈ l, a.1 ≤ aprod l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    intro a ha
    rw [aprod_cons]
    have he := hl e List.mem_cons_self
    have htail : ∀ v ∈ l, 1 ≤ v.1 := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_mul_of_one_le_right (by linarith) (one_le_aprod htail)
    · exact (ih htail a ha).trans (le_mul_of_one_le_left (by linarith [one_le_aprod htail]) he)

end

end Goldbach.DS5Variance

namespace Goldbach

open Finset DS5Plan DS5Variance

/-- Additive windows for dyadic prime boxes of degrees two through seven. -/
theorem ds5_prime_box_window : primeBoxWindow := by
  intro H t _ _
  obtain ⟨K, hK, hTwist⟩ := ds_twisted_prefix_of H
  refine ⟨7 * windowConstant K, 28, mul_pos (by norm_num) (windowConstant_pos K), ?_⟩
  intro X d h _ χ l hX hd hh1 hhX hlen2 hlen7 hl
  let Z := max 2 (x X ^ t)
  have hZ2 : 2 ≤ Z := le_max_left _ _
  have hK' := windowConstant_pos K
  have hx0 : 0 ≤ x X := Nat.cast_nonneg X
  have hZ : 0 < x X ^ t := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hlow (a : ℝ × ℝ) (ha : a ∈ l) : Z ≤ a.1 := (hl a ha).1
  have h₁ (a : ℝ × ℝ) (ha : a ∈ l) : 1 ≤ a.1 := by linarith [hZ2, hlow a ha]
  have hleft :
      (∑ u ∈ Icc (X / 8) (3 * X),
        ‖(DSBox.atom χ l (u + h) - DSBox.atom χ l u) -
          (if χ = 1 then ((DSBox.cont l (u + h) - DSBox.cont l u : ℝ) : ℂ) else 0)‖ ^ 2) =
        DSBox.Var χ l (Icc (X / 8) (3 * X)) h := by
    unfold DSBox.Var DSBox.Wbox
    refine sum_congr rfl fun s _ => ?_
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    split_ifs <;> push_cast <;> ring
  rw [hleft]
  by_cases hPi : DSBox.aprod l ≤ 4 * x X
  · have hmain := dyadic_box_bound_le hK hTwist hZ2 χ hX hd hh1 hhX hlen2 hlen7
      (fun a ha => ⟨h₁ a ha, (hl a ha).2.1, (hl a ha).2.2, by linarith [hlow a ha],
        (endpoint_le_aprod h₁ a ha).trans hPi⟩)
      (fun _ a ha => hZ2.trans (hlow a ha))
    calc _ ≤ 7 * (windowConstant K * L X ^ 28 *
        (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))) := hmain
      _ = 7 * windowConstant K * L X ^ 28 *
          (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add le_rfl
        split_ifs
        · exact div_le_div_of_nonneg_left (by positivity) hZ (le_max_right _ _)
        · exact le_rfl
  · have hp (a : ℝ × ℝ) (ha : a ∈ l) : 0 < a.1 ∧ a.1 ≤ a.2 :=
      ⟨by linarith [h₁ a ha], (hl a ha).2.1⟩
    have hv : DSBox.Var χ l (Icc (X / 8) (3 * X)) h = 0 := by
      unfold DSBox.Var
      refine sum_eq_zero fun s hs => ?_
      have hsX : s ≤ 3 * X := (mem_Icc.mp hs).2
      have hs' : (s : ℝ) + h ≤ 4 * x X := by
        unfold x
        exact_mod_cast (by omega : s + h ≤ 4 * X)
      rw [DSBox.Wbox_eq_zero_of_lt χ hp (hs'.trans_lt (lt_of_not_ge hPi)),
        DSBox.Wbox_eq_zero_of_lt χ hp (by linarith [lt_of_not_ge hPi, Nat.cast_nonneg (α := ℝ) h])]
      simp
    rw [hv]
    apply mul_nonneg (by positivity)
    apply add_nonneg (mul_nonneg hx0 (Nat.cast_nonneg h))
    split_ifs <;> positivity

end Goldbach
