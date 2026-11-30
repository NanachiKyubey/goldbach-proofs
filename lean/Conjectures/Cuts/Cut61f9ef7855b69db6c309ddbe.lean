import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Cuts.Cut61f9ef7855b69db6c309ddbe :
    (∀ X : ℕ, 2 ≤ X →
      let I := Finset.Ioc X (2 * X)
      let N (h : ℕ) : ℝ := ((I.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      let S (h : ℕ) : ℝ := ∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)
      Real.log (X : ℝ) ^ 2 * (N 2 + N 4) ≤ S 2 + S 4) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ B : ℕ, ∃ X : ℕ, max B 2 ≤ X ∧
      let I := Finset.Ioc X (2 * X)
      let N (h : ℕ) : ℝ := ((I.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
      κ * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ N 2 + N 4) →
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 ≤ x3 ∧ x1 * ↑x3 < ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x4 + (2 : ℕ)) + ∑ x4 ∈ Finset.Ioc x3 ((2 : ℕ) * x3), ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x4 + (4 : ℕ)) := by
  intro finiteBound recurrent
  obtain ⟨κ, hκ, many⟩ := recurrent
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  intro B
  obtain ⟨X, hX, hc⟩ := many B
  have htwo : 2 ≤ X := (le_max_right B 2).trans hX
  have hone : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X from htwo)
  have xpos : (0 : ℝ) < (X : ℝ) := zero_lt_one.trans hone
  have logpos : 0 < Real.log (X : ℝ) ^ 2 := pow_pos (Real.log_pos hone) 2
  let I := Finset.Ioc X (2 * X)
  let N (h : ℕ) : ℝ := ((I.filter (fun n => Nat.Prime n ∧ Nat.Prime (n + h))).card : ℝ)
  let S (h : ℕ) : ℝ := ∑ n ∈ I, ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h)
  have lower : κ * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ N 2 + N 4 := hc
  refine ⟨X, (le_max_left B 2).trans hX, ?_⟩
  change (κ / 2) * (X : ℝ) < S 2 + S 4
  calc
    (κ / 2) * (X : ℝ) < κ * (X : ℝ) := mul_lt_mul_of_pos_right (half_lt_self hκ) xpos
    _ ≤ (N 2 + N 4) * Real.log (X : ℝ) ^ 2 := (div_le_iff₀ logpos).mp lower
    _ = Real.log (X : ℝ) ^ 2 * (N 2 + N 4) := mul_comm _ _
    _ ≤ S 2 + S 4 := finiteBound X htwo
