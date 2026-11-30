import Mathlib

/- Growth estimate for the window contamination weight: any fixed multiple of
`√(2X)·log(2+2X)` is eventually absorbed by `X/(log X)^2`.

Strategy: write `Y = X^{1/8}` (three nested square roots, so `Y^8 = X`, `Y^4 = √X`).
For `X ≥ 4` we have `log(2+2X) ≤ log(X^2) = 2 log X`, and `log X = log(Y^8) = 8 log Y ≤ 8Y`.
Hence `(log X)^2 ≤ 64 Y^2`, `log(2+2X) ≤ 16 Y` and `√(2X) = √2 · Y^4`, so
`x1 · √(2X) · log(2+2X) · (log X)^2 ≤ (1024 √2 x1) · Y^7`, which is `≤ Y^8 = X`
as soon as `Y ≥ 1024 √2 x1`, i.e. `X ≥ (1024 √2 x1)^8`. -/
namespace Conjectures.Cuts.Task3a60493b04e7bcc01bff624f_aux


private lemma main {x1 : ℝ} (hx1 : 0 < x1) :
    ∃ x3 : ℕ, ∀ x4 : ℕ, x3 ≤ x4 →
      x1 * (Real.sqrt ((2:ℝ) * (x4:ℝ)) * Real.log ((2:ℝ) + (2:ℝ) * (x4:ℝ))) ≤
        (x4:ℝ) / Real.log (x4:ℝ) ^ (2:ℕ) := by
  set A : ℝ := 1024 * Real.sqrt 2 * x1
  have hA : 0 ≤ A := by positivity
  obtain ⟨x3, hx3⟩ := exists_nat_ge (max 4 (A ^ 8))
  refine ⟨x3, fun x4 hx4 => ?_⟩
  have hx3x4 : (x3:ℝ) ≤ (x4:ℝ) := by exact_mod_cast hx4
  have hX4 : (4:ℝ) ≤ (x4:ℝ) := le_trans (le_max_left _ _) (le_trans hx3 hx3x4)
  have hXA : A ^ 8 ≤ (x4:ℝ) := le_trans (le_max_right _ _) (le_trans hx3 hx3x4)
  have hX0 : (0:ℝ) ≤ (x4:ℝ) := by positivity
  set X : ℝ := (x4:ℝ)
  set Y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt X))
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hY2 : Y ^ 2 = Real.sqrt (Real.sqrt X) := by
    rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hY4 : Y ^ 4 = Real.sqrt X := by
    calc Y ^ 4 = (Y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt X)) ^ 2 := by rw [hY2]
      _ = Real.sqrt X := by rw [sq]; exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hY8 : Y ^ 8 = X := by
    calc Y ^ 8 = (Y ^ 4) ^ 2 := by ring
      _ = (Real.sqrt X) ^ 2 := by rw [hY4]
      _ = X := by rw [sq]; exact Real.mul_self_sqrt hX0
  have hYpos : 0 < Y := by
    by_contra h
    have hle : Y ≤ 0 := le_of_not_gt h
    have hz : Y = 0 := le_antisymm hle hY0
    have h0 : Y ^ 8 = 0 := by rw [hz]; ring
    linarith [hY8]
  -- Y ≥ A
  have hYA : A ≤ Y := by
    have hstep : Real.sqrt (A ^ 8) ≤ Real.sqrt X := Real.sqrt_le_sqrt hXA
    have hstep2 : Real.sqrt (Real.sqrt (A ^ 8)) ≤ Real.sqrt (Real.sqrt X) :=
      Real.sqrt_le_sqrt hstep
    have hstep3 : Real.sqrt (Real.sqrt (Real.sqrt (A ^ 8))) ≤ Y :=
      Real.sqrt_le_sqrt hstep2
    have e1 : Real.sqrt (A ^ 8) = A ^ 4 := by
      have h : A ^ 8 = (A ^ 4) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e2 : Real.sqrt (A ^ 4) = A ^ 2 := by
      have h : A ^ 4 = (A ^ 2) ^ 2 := by ring
      rw [h, Real.sqrt_sq (by positivity)]
    have e3 : Real.sqrt (A ^ 2) = A := Real.sqrt_sq hA
    rw [e1, e2, e3] at hstep3
    exact hstep3
  -- logs
  have hlogY : Real.log Y ≤ Y := le_trans (Real.log_le_sub_one_of_pos hYpos) (by linarith)
  have hlogX : Real.log X ≤ 8 * Y := by
    calc Real.log X = Real.log (Y ^ 8) := by rw [hY8]
      _ = 8 * Real.log Y := Real.log_pow Y 8
      _ ≤ 8 * Y := by gcongr
  have hlogXnn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogsq : (Real.log X) ^ 2 ≤ 64 * Y ^ 2 := by
    have h : (Real.log X) ^ 2 ≤ (8 * Y) ^ 2 := by nlinarith
    linarith
  have hlog2 : Real.log (2 + 2 * X) ≤ 2 * Real.log X := by
    have hle : 2 + 2 * X ≤ X ^ 2 := by nlinarith
    calc Real.log (2 + 2 * X) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log X := Real.log_pow X 2
  have hlog2b : Real.log (2 + 2 * X) ≤ 16 * Y := by linarith
  have hsq : Real.sqrt (2 * X) = Real.sqrt 2 * Y ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) X, hY4]
  have hmain : x1 * (Real.sqrt (2 * X) * Real.log (2 + 2 * X)) * (Real.log X) ^ 2 ≤ X := by
    calc x1 * (Real.sqrt (2 * X) * Real.log (2 + 2 * X)) * (Real.log X) ^ 2
        ≤ x1 * ((Real.sqrt 2 * Y ^ 4) * (16 * Y)) * (64 * Y ^ 2) := by
          rw [hsq]; gcongr
      _ = A * Y ^ 7 := by simp only [A]; ring
      _ ≤ Y * Y ^ 7 := by gcongr
      _ = Y ^ 8 := by ring
      _ = X := hY8
  rw [le_div_iff₀ (pow_pos hlogXpos 2)]
  exact hmain

end Conjectures.Cuts.Task3a60493b04e7bcc01bff624f_aux

theorem Conjectures.Cuts.Task3a60493b04e7bcc01bff624f :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      x1 * (√((2 : ℝ) * ↑x4) * Real.log ((2 : ℝ) + (2 : ℝ) * ↑x4)) ≤
        ↑x4 / Real.log ↑x4 ^ (2 : ℕ) := by
  intro x1 hx1
  exact Conjectures.Cuts.Task3a60493b04e7bcc01bff624f_aux.main hx1
