import Goldbach.DoubleSieveBox

/-!
# Double sieve 4, module B2, part 1: one dyadic box of two to five intervals

The DS proof (`Goldbach/DoubleSieveBox.lean`, `Goldbach/DoubleSieveBoxDyadic.lean`, imported, never
edited) is stated for boxes of five dyadic intervals and the roughness `sr2Z X dsTheta`. Here:

* `dyadic_range_le`: `DSBox.dyadic_range` for a box of at most five intervals, with the same
  bound (a shorter box has smaller constants: `E ^ (2 len) ≤ E ^ 10`, `21 ^ len ≤ 21 ^ 5`,
  `(1 / log 2) ^ len ≤ (1 / log 2) ^ 5`);
* `box_range_bound_le`: `DSBox.box_range_bound` with a general roughness `Z ≥ 2` in place of
  `sr2Z X dsTheta`, for two to five intervals;
* `dyadic_box_bound_le`: `DSBox.dyadic_box_bound` for two to five intervals and general `Z`. For
  `X < 8` the window starting at `0` need not vanish when the box has only two intervals; it is
  the window of length `h - 1` starting at `1` (`Wbox` vanishes below `4`), hence the factor `7`
  in place of `6`.
-/

open Finset

namespace Goldbach.DS4Box

open Goldbach.DSBox

noncomputable section

variable {d : ℕ} [NeZero d]

theorem one_le_inv_log_two : (1 : ℝ) ≤ 1 / Real.log 2 := by
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [le_div_iff₀ h0]
  linarith

/-- The energy bound of `box_energy` for a box of `n ≤ 5` intervals is at most the one for five. -/
theorem energy_le_five {E P Qc T₀ θ : ℝ} {n : ℕ} (hn : n ≤ 5) (hE : 1 ≤ E) (hP : 0 ≤ P)
    (hQ : 0 ≤ Qc) (hT₀ : 0 < T₀) (hθ : 0 ≤ θ) :
    θ * (2 * E ^ (2 * n) * P) + θ ^ 2 * (2 * E ^ (2 * n) * Qc) + 3 * (2 * 21 ^ n * P) ^ 2 / T₀ ≤
      2 * E ^ 10 * P * θ + 2 * E ^ 10 * Qc * θ ^ 2 + 3 * (2 * 21 ^ 5 * P) ^ 2 / T₀ := by
  have hE2 : E ^ (2 * n) ≤ E ^ 10 := pow_le_pow_right₀ hE (by omega)
  have h21 : (21 : ℝ) ^ n ≤ 21 ^ 5 := pow_le_pow_right₀ (by norm_num) hn
  have t1 : θ * (2 * E ^ (2 * n) * P) ≤ 2 * E ^ 10 * P * θ := by
    have := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hP hθ)
    nlinarith
  have t2 : θ ^ 2 * (2 * E ^ (2 * n) * Qc) ≤ 2 * E ^ 10 * Qc * θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hE2 (mul_nonneg hQ (sq_nonneg θ))
    nlinarith
  have t3 : 3 * (2 * 21 ^ n * P) ^ 2 / T₀ ≤ 3 * (2 * 21 ^ 5 * P) ^ 2 / T₀ := by
    apply div_le_div_of_nonneg_right _ hT₀.le
    have h1 : 2 * (21 : ℝ) ^ n * P ≤ 2 * 21 ^ 5 * P := by
      have := mul_le_mul_of_nonneg_right h21 hP
      linarith
    have h0 : 0 ≤ 2 * (21 : ℝ) ^ n * P := by positivity
    have := pow_le_pow_left₀ h0 h1 2
    linarith
  linarith

/-- **Steps 2–4** (`DSBox.dyadic_range`) for a box of at most five dyadic intervals and the
windows starting in `[Y, 2Y)`, with the bound of five intervals. -/
theorem dyadic_range_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) (χ : DirichletCharacter ℂ d)
    {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 5) {A amax T₀ Lg : ℝ} (hA : 1 ≤ A)
    (hT₀ : 1 ≤ T₀)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hLg : Real.log (4 * d * amax * (T₀ + 2)) ≤ Lg)
    {Y h : ℕ} (hY : 1 ≤ Y) (hh : 1 ≤ h) (hhY : h ≤ 16 * Y) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤
      16 * (2 * (Y : ℝ) + h) ^ 2 / Y *
        (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * aprod l * (2 * (h : ℝ) / Y) +
          2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * (if χ = 1 then aprod l ^ 2 / A else 0) *
            (2 * (h : ℝ) / Y) ^ 2 +
          3 * (2 * 21 ^ 5 * aprod l) ^ 2 / T₀) +
        2 * Y * ((1 / Real.log 2) ^ 5) ^ 2 := by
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
        (1 / Real.log 2) ^ 5 := by
    intro s x hx1 hx2
    have := Wbox_comp χ hne (fun h1 e he => ⟨hχ h1 e he, (hl e he).2.1, (hl e he).2.2.1⟩) s h
      hx1 hx2
    exact this.trans (pow_le_pow_right₀ one_le_inv_log_two hlen)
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
    hY hh (Lip := (1 / Real.log 2) ^ 5)
    (Q₁ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * aprod l)
    (Q₂ := 2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ 10 * (if χ = 1 then aprod l ^ 2 / A else 0))
    (Q₃ := 3 * (2 * 21 ^ 5 * aprod l) ^ 2 / T₀) (by positivity) (by positivity) hcomp
    (fun θ hθ hθle => by
      have hb := box_energy hK hT χ hne hlen hA hT₀ hl hχ hLg hθ.le (hθle.trans hθmax)
      exact ⟨hb.1, hb.2.trans (energy_le_five hlen hE1 hPi0 hQ (by linarith) hθ.le)⟩)
  exact hpipe

/-- `DSBox.box_range_bound` for at most five intervals and a general roughness `Z ≥ 2`. -/
theorem box_range_bound_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h)
    (hhX : h ≤ X) {l : List (ℝ × ℝ)} (hne : l ≠ []) (hlen : l.length ≤ 5)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ Z / 2 ≤ e.1 ∧ e.1 ≤ x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) (hPi : aprod l ≤ 4 * x X) {Y : ℕ} (hY1 : 1 ≤ Y)
    (hYlo : x X ≤ 16 * (Y : ℝ)) (hYhi : (Y : ℝ) ≤ 11 * x X) :
    Var χ l (Finset.Ico Y (2 * Y)) h ≤ CK K * L X ^ 20 *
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
  have hdy := dyadic_range_le hK hT χ hne hlen (A := Z / 2) (amax := x X)
    (T₀ := x X ^ 3) (Lg := 5 * L X) (by linarith) hT₀ hl hχ (bigLog_le_L hX hd) hY1 hh1 hhY
  have hGeq : (44 * ((9 * K + 5) * (5 * L X) ^ 2)) ^ 10 =
      (1100 * (9 * K + 5)) ^ 10 * L X ^ 20 := by ring
  have hg0 : (0 : ℝ) ≤ (1100 * (9 * K + 5)) ^ 10 := by positivity
  have hLp1 : (1 : ℝ) ≤ L X ^ 20 := one_le_pow₀ hL1
  have hG0 : (0 : ℝ) ≤ (1100 * (9 * K + 5)) ^ 10 * L X ^ 20 := by positivity
  have hU0 : (0 : ℝ) ≤ x X * (h : ℝ) := by positivity
  rw [hGeq] at hdy
  by_cases h1 : χ = 1
  · rw [if_pos h1] at hdy
    rw [if_pos h1]
    have har := range_arith (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := Z) (G := (1100 * (9 * K + 5)) ^ 10 * L X ^ 20) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 5) ^ 2) (io := 1) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lam_le (by norm_num)
    rw [one_mul, one_mul] at har
    refine hdy.trans (har.trans ?_)
    have hV0 : (0 : ℝ) ≤ x X * (h : ℝ) ^ 2 / Z := by
      have : (0 : ℝ) < Z := by linarith
      positivity
    exact final_arith hg0 hLp1 hU0 hV0
  · rw [if_neg h1] at hdy
    rw [if_neg h1]
    have har := range_arith (X := x X) (h := (h : ℝ)) (Y := (Y : ℝ)) (Pi := aprod l)
      (Z := Z) (G := (1100 * (9 * K + 5)) ^ 10 * L X ^ 20) (T₀ := x X ^ 3)
      (lam := ((1 / Real.log 2) ^ 5) ^ 2) (io := 0) (by linarith) hh1r hhXr (by linarith) hYhi
      hPi0 hPi hZ2 hG0 rfl (by positivity) lam_le le_rfl
    rw [zero_mul, zero_mul] at har
    refine hdy.trans (har.trans ?_)
    exact final_arith hg0 hLp1 hU0 le_rfl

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

/-- `DSBox.dyadic_box_bound` for a box of two to five dyadic intervals, all windows. -/
theorem dyadic_box_bound_le {K : ℝ} (hK : 0 < K) (hT : TwistBound K) {X h : ℕ} {Z : ℝ}
    (hZ2 : 2 ≤ Z) (χ : DirichletCharacter ℂ d) (hX : 3 ≤ X) (hd : d ≤ X) (hh1 : 1 ≤ h)
    (hhX : h ≤ X) {l : List (ℝ × ℝ)} (hlen2 : 2 ≤ l.length) (hlen : l.length ≤ 5)
    (hl : ∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ Z / 2 ≤ e.1 ∧ e.1 ≤ x X)
    (hχ : χ = 1 → ∀ e ∈ l, 2 ≤ e.1) :
    Var χ l (Finset.Icc (X / 8) (3 * X)) h ≤ 7 * (CK K * L X ^ 20 *
      (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0))) := by
  have hne : l ≠ [] := by
    intro h0
    rw [h0] at hlen2
    simp at hlen2
  set R : ℝ := CK K * L X ^ 20 *
    (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / Z else 0)) with hR
  have hCK := CK_pos K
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

end

end Goldbach.DS4Box
