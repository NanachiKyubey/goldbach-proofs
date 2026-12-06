import Goldbach.Main8
import Goldbach.SquareShift

/-! Prime sums and differences at square shifts under GRH. -/

namespace Goldbach

/-- Under GRH, near every even `n` there is a sum of two primes at distance twice a small square. -/
theorem goldbach_plus_two_squares (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2 :=
  goldbach_plus_two_squares_of (goldbach_row_sum_energy H)

/-- Under GRH, a square shift of each even `n` is a difference of primes with the larger at most `4n`. -/
theorem goldbach_plus_two_squares_diff (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q :=
  goldbach_plus_two_squares_diff_of (goldbach_row_diff_energy H)

/-- Under GRH, one square shift gives both a prime sum and a bounded prime difference. -/
theorem goldbach_plus_two_squares_both (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (n S : ℕ), Even n → 3 ≤ n →
      C * (Real.log (2 * n)) ^ B < (S : ℝ) → 2 * S ^ 2 ≤ n →
      ∃ s, 1 ≤ s ∧ s ≤ S ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 * s ^ 2) ∧
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n ∧ p + (n + 2 * s ^ 2) = q) :=
  goldbach_plus_two_squares_both_of (goldbach_row_sum_energy H) (goldbach_row_diff_energy H)

end Goldbach
