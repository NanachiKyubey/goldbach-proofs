import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem masked_cosine_abs_le_one (s : Set ℝ) (a : ℝ) :
    |intervalIntegral (s.indicator fun t => Real.cos (a * t)) 0 1 MeasureTheory.volume| ≤ 1 := by
  have hb : ∀ t : ℝ, ‖s.indicator (fun u => Real.cos (a * u)) t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · simp [Set.indicator_of_notMem ht]
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := 1) (f := s.indicator fun t => Real.cos (a * t)) (fun t _ => hb t))

theorem Conjectures.Cuts.Taskf68cba421d7eed8c89c1e381 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℕ → ℕ := fun (x2 : ℕ) => Nat.log (2 : ℕ) (x2 + (2 : ℕ)) ^ (2 : ℕ); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - ↑x6 / ↑x5| ≤ ↑(x2 x3) / (↑x5 * ↑x3)}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => if x5 ^ (3 : ℕ) ≤ x4 then x1 x5 else (0 : ℝ); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => x1 x6 - x4 x5 x6; have x6 : ℕ → ℕ := fun (x6 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x6 / (2 : ℕ)); have x7 : ℕ → ℝ → ℝ := fun (x7 : ℕ) (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 x7), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x9 + (1 : ℕ)) * x8)) / ↑(x6 x7); have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | x9 ∉ x3 x8 ∧ (1 / 2 : ℝ) < x7 x8 x9}; have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => intervalIntegral ((x8 x9).indicator fun (x11 : ℝ) => Real.cos ((2 : ℝ) * Real.pi * ↑x10 * x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume; have x10 : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun (x10 x11 : ℕ) (x12 : ℕ → ℝ) => ∑ x13 ∈ Finset.range (x10 + (1 : ℕ) - x11), x12 x13 * x12 (x13 + x11); have x11 : ℕ → ℝ := fun (x11 : ℕ) => if (2 : ℕ) ∣ x11 then ((15 / 32 : ℝ) * if (3 : ℕ) ∣ x11 then (2 : ℝ) else (1 : ℝ)) * if (5 : ℕ) ∣ x11 then (4 : ℝ) else (3 : ℝ) else (0 : ℝ); ∃ (x12 : ℕ), ∀ x13 ≥ x12, Even x13 → ((2 : ℝ) * ∑ x16 ∈ Finset.Icc (x6 x13 ^ (2 : ℕ) + (1 : ℕ)) x13, if x13.sqrt < x16 ∧ x13 / (2 : ℕ) + x13 / (4 : ℕ) + x13 / (4 : ℕ) < x16 then (x10 x13 x16 (x5 x13) - ↑(x13 + (1 : ℕ) - x16) * x11 x16) * x9 x13 x16 else (0 : ℝ)) ≤ ↑x13 / (36864 : ℝ)) := by
  intro weight cutoff arcs truncated residual size wave mask coefficient correlation model
  refine ⟨276480, ?_⟩
  intro n hn heven
  let shifts := Finset.Icc (size n ^ 2 + 1) n
  let contributes (h : ℕ) : Prop := n.sqrt < h ∧ n / 2 + n / 4 + n / 4 < h
  let term (h : ℕ) : ℝ :=
    if contributes h then
      (correlation n h (residual n) - (n + 1 - h : ℕ) * model h) * coefficient n h
    else 0
  change 2 * (∑ h ∈ shifts, term h) ≤ (n : ℝ) / 36864
  -- With the frozen quarter-plus-quarter cutoff, the only possible surviving shift is n.
  have only_endpoint {h : ℕ} (hh : h ∈ shifts) (hc : contributes h) : h = n := by
    have hle := (Finset.mem_Icc.mp hh).2
    have hcut := hc.2
    obtain ⟨k, hk⟩ := heven
    omega
  have hlength : n + 1 - n = 1 := by omega
  have hcorrelation : correlation n n (residual n) = 0 := by
    simp [correlation, hlength, residual, truncated, weight]
  have hcoefficient : |coefficient n n| ≤ 1 :=
    masked_cosine_abs_le_one (mask n) (2 * Real.pi * (n : ℝ))
  have hmodel_nonneg : 0 ≤ model n := by
    dsimp only [model]
    split_ifs <;> norm_num
  have hmodel_upper : model n ≤ 15 / 4 := by
    dsimp only [model]
    split_ifs <;> norm_num
  have hterm : term n ≤ (15 / 4 : ℝ) := by
    dsimp only [term]
    split_ifs
    · rw [hcorrelation, hlength, Nat.cast_one, one_mul, zero_sub]
      calc
        -model n * coefficient n n ≤ |-model n * coefficient n n| := le_abs_self _
        _ = model n * |coefficient n n| := by rw [abs_mul, abs_neg, abs_of_nonneg hmodel_nonneg]
        _ ≤ model n := by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hcoefficient hmodel_nonneg
        _ ≤ 15 / 4 := hmodel_upper
    · norm_num
  have hsum : (∑ h ∈ shifts, term h) ≤ (15 / 4 : ℝ) := by
    calc
      (∑ h ∈ shifts, term h) ≤ ∑ h ∈ shifts, if h = n then (15 / 4 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro h hh
        by_cases heq : h = n
        · simpa only [heq, ite_true] using hterm
        · have hnot : ¬ contributes h := fun hc => heq (only_endpoint hh hc)
          simp only [term, hnot, heq, ite_false, le_refl]
      _ ≤ 15 / 4 := by
        simp only [Finset.sum_ite_eq']
        split_ifs <;> norm_num
  have hnReal : (276480 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (by linarith)
