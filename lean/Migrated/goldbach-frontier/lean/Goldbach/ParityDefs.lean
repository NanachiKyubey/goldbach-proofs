import Mathlib

/-!
# Exact pair counts and the 2-adic tower: frozen definitions and statements

No hypotheses: these elementary arithmetic statements do
not use GRH.

For `N ≡ 14 (mod 16)`, the number of ways to write `N = (y₁² + 2x₁²) + (y₂² + 2x₂²)` with `x₁, y₁, x₂, y₂` odd and
positive and `y₁² + 2x₁² ≡ 3 (mod 16)` is exactly `σ(N/2)/8` (`parity_pair_count`). Consequently
* if `v₂(σ(N/2)) = 3`, then `N = a + b` with `a ≡ 3`, `b ≡ 11 (mod 16)` and both `a`, `b` of the form `q^(4k+1)·m²`,
  `q` a prime `≡ 1, 3 (mod 8)`, `q ∤ m` (`parity_two_shapes`); in particular for `N = 2p`, `p ≡ 7 (mod 16)`
  (`parity_two_p`), and for `N = 2pq`, `p ≡ 5`, `q ≡ 3 (mod 8)` (`parity_two_pq`);
* in general `N = a + b` with `ρ(a), ρ(b) > 0` and `W(a) + W(b) + 1 ≤ v₂(σ(N/2))` (`parity_tower`).

Frozen: provers prove `theorem <name>_of : <name>` for each statement below and never edit this file.
-/

namespace Goldbach.Parity

open Finset

/-- `ρ(n)`: the number of pairs `(x, y)` of odd positive integers with `y² + 2x² = n`. -/
def rho (n : ℕ) : ℕ :=
  ((range (n + 1) ×ˢ range (n + 1)).filter
    (fun p : ℕ × ℕ => p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ p.2 ^ 2 + 2 * p.1 ^ 2 = n)).card

/-- `A(N) = Σ_{a + b = N, a ≡ 3 (mod 16)} ρ(a) ρ(b)`. -/
def pairCount (N : ℕ) : ℕ :=
  ∑ a ∈ (range N).filter (fun a => a % 16 = 3), rho a * rho (N - a)

/-- `W(n) = Σ v₂(e + 1)` over the primes `q ≡ 1, 3 (mod 8)` with `q^e ‖ n`. -/
def W (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (fun q => q % 8 = 1 ∨ q % 8 = 3), padicValNat 2 (n.factorization q + 1)

/-- The shape `q^(4k+1)·m²` with `q` a prime `≡ 1, 3 (mod 8)` and `q ∤ m`. -/
def PrimePowSq (a : ℕ) : Prop :=
  ∃ q k m : ℕ, q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2

/-- (a) The exact pair count: `8·A(N) = σ(N/2)` for `N ≡ 14 (mod 16)`. -/
def parity_pair_count : Prop :=
  ∀ N : ℕ, N % 16 = 14 → 8 * pairCount N = ArithmeticFunction.sigma 1 (N / 2)

/-- (b) Two prime powers times squares, when `v₂(σ(N/2)) = 3`. -/
def parity_two_shapes : Prop :=
  ∀ N : ℕ, N % 16 = 14 → padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2)) = 3 →
    ∃ a b : ℕ, a + b = N ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

/-- (b′) `N = 2p` with `p ≡ 7 (mod 16)`. -/
def parity_two_p : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 7 →
    ∃ a b : ℕ, a + b = 2 * p ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

/-- (b″) `N = 2pq` with `p ≡ 5`, `q ≡ 3 (mod 8)`. -/
def parity_two_pq : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p % 8 = 5 → q % 8 = 3 →
    ∃ a b : ℕ, a + b = 2 * p * q ∧ a % 16 = 3 ∧ b % 16 = 11 ∧ PrimePowSq a ∧ PrimePowSq b

/-- (c) The 2-adic tower: some pair has `W(a) + W(b) + 1 ≤ v₂(σ(N/2))`. -/
def parity_tower : Prop :=
  ∀ N : ℕ, N % 16 = 14 → ∃ a, a < N ∧ a % 16 = 3 ∧ 0 < rho a ∧ 0 < rho (N - a) ∧
    W a + W (N - a) + 1 ≤ padicValNat 2 (ArithmeticFunction.sigma 1 (N / 2))

/-! Sanity checks (small cases, by evaluation in the kernel). -/

example : rho 3 = 1 := by decide +kernel
example : rho 27 = 2 := by decide +kernel
example : pairCount 30 = 3 := by decide +kernel

end Goldbach.Parity
