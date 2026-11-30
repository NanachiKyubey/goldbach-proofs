import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Cuts.Cut69c2a48db3a613890c3e3158 :
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      let P := (Finset.Ioc X (2 * X)).filter Nat.Prime
      let N := (Finset.range (2 * X)).filter (fun n => n ^ 2 + 1 < 2 * X)
      (P.card : ℝ) * (N.card : ℝ) ≤ C * (X : ℝ) * Real.sqrt (2 * (X : ℝ)) / Real.log (X : ℝ)) →
    (∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ k : ℕ,
      let X : ℕ := 2 ^ k
      let P := (Finset.Ioc X (2 * X)).filter Nat.Prime
      let N := (Finset.range (2 * X)).filter (fun n => n ^ 2 + 1 < 2 * X)
      B < X ∧ 2 ≤ X ∧ c * Real.sqrt (2 * (X : ℝ)) / Real.log (X : ℝ) ≤
        ((N.filter (fun n => n ^ 2 + 1 ∈ P)).card : ℝ)) →
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.filter Nat.Prime (Finset.Ioc x1 ((2 : ℕ) * x1)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range ((2 : ℕ) * x2) | x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x2}; ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∀ (x4 : ℕ), ∃ (x5 : ℕ), x4 < x5 ∧ x3 * (↑(x1 x5).card * ↑(x2 x5).card) ≤ ↑x5 * ↑{x6 ∈ x2 x5 | x6 ^ (2 : ℕ) + (1 : ℕ) ∈ x1 x5}.card := by
  intro productBound primeCount
  obtain ⟨C, hC, upper⟩ := productBound
  obtain ⟨c, hc, lower⟩ := primeCount
  refine ⟨c / C, div_pos hc hC, ?_⟩
  intro B
  obtain ⟨k, hB, htwo, many⟩ := lower B
  let X : ℕ := 2 ^ k
  let P := (Finset.Ioc X (2 * X)).filter Nat.Prime
  let N := (Finset.range (2 * X)).filter (fun n => n ^ 2 + 1 < 2 * X)
  let hits := N.filter (fun n => n ^ 2 + 1 ∈ P)
  let R := Real.sqrt (2 * (X : ℝ))
  let L := Real.log (X : ℝ)
  have hlarge : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X from htwo)
  have hX : (0 : ℝ) < (X : ℝ) := zero_lt_one.trans hlarge
  have hlog : 0 < L := Real.log_pos hlarge
  have hU : (P.card : ℝ) * (N.card : ℝ) ≤ C * (X : ℝ) * R / L := upper X htwo
  have hD : c * R / L ≤ (hits.card : ℝ) := many
  refine ⟨X, hB, ?_⟩
  change c / C * ((P.card : ℝ) * (N.card : ℝ)) ≤ (X : ℝ) * (hits.card : ℝ)
  calc
    _ ≤ c / C * (C * (X : ℝ) * R / L) := mul_le_mul_of_nonneg_left hU (div_pos hc hC).le
    _ = (X : ℝ) * (c * R / L) := by field_simp [hC.ne', hlog.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hX.le
