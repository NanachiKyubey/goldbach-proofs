import GRHCompact.Statements
import Goldbach.Defs

/-!
# Interface statements for the dilution barrier (no-go theorem for Goldbach at one `N`)

Shared definitions and interface statements for the dilution barrier proof.

Headline (`BarrierStatement`). For every `N ≥ 17` there is `w : ℕ → ℝ` with
* `w` supported on the primes `p < N`, `0 ≤ w p ≤ 3 log p`;
* no Goldbach pair at `N`: `w a * w b = 0` whenever `a + b = N`;
* for every modulus `1 ≤ q ≤ N²`, every Dirichlet character `χ` mod `q` and every `y ≤ N`,
  `‖∑_{1 ≤ n ≤ y} (w n − Λ₁ n) χ(n)‖ ≤ 26 √(y+1) log N`, where `Λ₁ = primeLog` is `log` on primes;
* the same bound for `e(n k / N³)` for every `k ≤ N³` (a `1/N³`-net of `[0,1]`).

Construction (`barrierWeight N σ`, `σ : Fin N → Fin 6`). A prime `p < N` with `N − p` prime and
`2p ≠ N` is *paired*; the pair `{p, N − p}` reads the choice at its smaller member `r`: the smaller
member gets `3 log` iff `σ r % 3 = 0`, the larger iff `σ r % 3 = 1`. Any other prime `p < N` with
`2p ≠ N` is a *singleton*: it gets `2 log p` iff `σ p % 2 = 0`. The prime `N/2` (if any) gets `0`.
Averaged over `σ` (uniform on `Fin N → Fin 6`) every paired or singleton prime has mean `log p`.

Proof route: elementary Chernoff–Hoeffding by counting (`Finset.prod_univ_sum`, convexity of `exp`,
`Real.cosh_le_exp_half_sq`), no measure theory; union bound over at most `(N+1)(N⁴+N³+1)` tests.
The GRH corollary (`BarrierGRHStatement`) adds `vonMangoldt_character_bound` and Mathlib's
`Chebyshev.psi_sub_theta_le`.
-/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

/-! ## Definitions -/

/-- `Λ₁(n) = log n` on primes, `0` elsewhere (prime powers are deliberately excluded). -/
def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- The choice read at index `m` (`0` outside `Fin N`). -/
def barrierChoice (N : ℕ) (σ : Fin N → Fin 6) (m : ℕ) : ℕ :=
  if h : m < N then ((σ ⟨m, h⟩ : Fin 6) : ℕ) else 0

/-- The random dilution of the primes below `N` attached to the choice function `σ`. -/
def barrierWeight (N : ℕ) (σ : Fin N → Fin 6) (n : ℕ) : ℝ :=
  if n < N ∧ n.Prime ∧ 2 * n ≠ N then
    if (N - n).Prime then
      (if barrierChoice N σ (min n (N - n)) % 3 = (if n ≤ N - n then 0 else 1)
        then 3 * Real.log n else 0)
    else
      (if barrierChoice N σ n % 2 = 0 then 2 * Real.log n else 0)
  else 0

/-- The admissibility conditions on a mimic weight at `N` (support, sieve majorant, no pair). -/
def IsBarrierWeight (N : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ n, w n ≠ 0 → n.Prime ∧ n < N) ∧
  (∀ n, 0 ≤ w n ∧ w n ≤ 3 * primeLog n) ∧
  (∀ a b : ℕ, a + b = N → w a * w b = 0)

/-- The deviation `∑_{1 ≤ n ≤ y} (w n − Λ₁ n) c(n)` of `w` from the primes against a test `c`. -/
def barrierDev (w : ℕ → ℝ) (c : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 y, (((w n - primeLog n : ℝ)) : ℂ) * c n

/-- The deviation bound `26 √(y+1) log N`. -/
def barrierBound (N y : ℕ) : ℝ := 26 * Real.sqrt ((y : ℝ) + 1) * Real.log N

/-- The Dirichlet-character test `n ↦ χ(n mod q)`. -/
def charTest (q : ℕ) (χ : DirichletCharacter ℂ q) : ℕ → ℂ := fun n => χ (n : ZMod q)

/-- The additive test `n ↦ e(n k / N³)`. -/
def expTest (N k : ℕ) : ℕ → ℂ := fun n => e ((n : ℝ) * ((k : ℝ) / (N : ℝ) ^ 3))

/-! ## Headline statements -/

/-- **Dilution barrier.** -/
def BarrierStatement : Prop :=
  ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ, IsBarrierWeight N w ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev w (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y)

/-- **Dilution barrier under GRH**: the mimic has GRH-strength character sums itself. -/
def BarrierGRHStatement : Prop :=
  DirichletLZerosOnLine → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ,
    IsBarrierWeight N w ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, 2 ≤ y → y ≤ N →
      ‖(∑ n ∈ Icc 1 y, ((w n : ℝ) : ℂ) * χ (n : ZMod q)) - (if χ = 1 then (y : ℂ) else 0)‖ ≤
        C * Real.sqrt y * Real.log N ^ 2

/-! ## Module interfaces -/

/-- B1 (`BarrierHoeffding`): Chernoff–Hoeffding by counting, for independent uniform choices in
`Fin 6`. -/
def barrier_hoeffding : Prop :=
  ∀ (m : ℕ) (X : Fin m → Fin 6 → ℝ) (b : Fin m → ℝ) (V t : ℝ),
    (∀ i, ∑ k, X i k = 0) → (∀ i k, |X i k| ≤ b i) → (∑ i, b i ^ 2 ≤ V) → 0 < V → 0 ≤ t →
    ((univ.filter fun σ : Fin m → Fin 6 => t ≤ ∑ i, X i (σ i)).card : ℝ) ≤
      (6 : ℝ) ^ m * Real.exp (-(t ^ 2) / (2 * V))

/-- B2a (`BarrierWeight`): every realization is an admissible mimic with no pair at `N`. -/
def barrier_weight_basic : Prop :=
  ∀ (N : ℕ) (σ : Fin N → Fin 6), IsBarrierWeight N (barrierWeight N σ)

/-- B2b (`BarrierDecompose`): against a real test, the deviation is a sum of independent
mean-zero bounded group terms plus a deterministic term of size at most `log N`. -/
def barrier_decompose : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) → ∀ y ≤ N,
    ∃ (X : Fin N → Fin 6 → ℝ) (b : Fin N → ℝ) (d₀ : ℝ),
      (∀ i, ∑ k, X i k = 0) ∧ (∀ i k, |X i k| ≤ b i) ∧
      (∑ i, b i ^ 2 ≤ 12 * ((y : ℝ) + 1) * Real.log N) ∧ |d₀| ≤ Real.log N ∧
      ∀ σ : Fin N → Fin 6,
        ∑ n ∈ Icc 1 y, (barrierWeight N σ n - primeLog n) * c n = ∑ i, X i (σ i) + d₀

/-- B3 (`BarrierTail`): one complex test fails for at most `4 · 6^N / N^6` choice functions. -/
def barrier_tail : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∀ y ≤ N,
    ((univ.filter fun σ : Fin N → Fin 6 =>
        barrierBound N y < ‖barrierDev (barrierWeight N σ) c y‖).card : ℝ) ≤
      4 * (6 : ℝ) ^ N / (N : ℝ) ^ 6

/-- B4a (`BarrierCount`): the number of Dirichlet characters to moduli `1 ≤ q ≤ M`. -/
def barrier_char_count : Prop :=
  ∀ M : ℕ, ∑ q ∈ Icc 1 M, Nat.card (DirichletCharacter ℂ q) ≤ M ^ 2

end

end Goldbach
