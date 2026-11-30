import Mathlib

/-!
# Cut of `L-goldbach-cut-a488b186214845a3065b2df2`

For every even `N > 1000` beyond a threshold the task asks for primes `p, q` and five
positive binary exponents with `N = p + q + ∑ i, 2 ^ (a i + 1)`.

Two independent inputs are isolated.

* `h1` (analytic): for every sufficiently large even `N > 1000` the number of admissible
  pairs `(p, a)` is positive; here `p` is prime, every exponent is at most `N`, and
  `N - (p + ∑ i, 2 ^ (a i + 1))` is prime.  This positivity of the weighted
  representation count is the circle-method input and is the true obstruction.
* `h2` (combinatorial): a positive admissible count yields an actual witness together with
  its exponent tuple.  It only reads one member of a finite set and rewrites a
  natural-number equation.

Both filters use decidable predicates only, so each child prints and reads back as one term.
-/

-- child 1 zh: 解析输入：每个充分大的偶数 N > 1000 的可容许 (p, a) 对数（p 素、指数不超过 N、N−(p+Σ2^(a_i+1)) 为素数）为正；即圆法给出的加权表示数正性。
-- child 1 en: Analytic input: for every sufficiently large even N > 1000, the number of admissible pairs (p, a) with p prime, every exponent at most N, and N - (p + sum i, 2^(a_i+1)) prime is positive; this is the circle-method positivity of the weighted representation count.
-- child 2 zh: 组合提取：可容许对数为正时取出一个见证 (p, q, a) 并核对 N = p + q + Σ_i 2^(a_i+1)。
-- child 2 en: Combinatorial extraction: a positive admissible count yields a witness (p, q, a) with N = p + q + sum i, 2^(a_i+1).

theorem Conjectures.Cuts.Cuta745e703e98ad14acc41b0ad
    (h1 : ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → (1000 : ℕ) < N → Even N →
      0 < ((((Finset.range (N + 1)).product
          (Fintype.piFinset fun _ : Fin 5 => Finset.range (N + 1))).filter
          (fun pa => Nat.Prime pa.1 ∧
            Nat.Prime (N - (pa.1 + ∑ i : Fin 5, 2 ^ (pa.2 i + 1))))).card : ℝ))
    (h2 : ∀ (N : ℕ), 0 < ((((Finset.range (N + 1)).product
        (Fintype.piFinset fun _ : Fin 5 => Finset.range (N + 1))).filter
        (fun pa => Nat.Prime pa.1 ∧
          Nat.Prime (N - (pa.1 + ∑ i : Fin 5, 2 ^ (pa.2 i + 1))))).card : ℝ) →
      ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧
        ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) :
    (∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → (1000 : ℕ) < N → Even N → ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧
      ∃ (a : Fin 5 → ℕ), N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) := by
  classical
  obtain ⟨N₀, hN⟩ := h1
  exact ⟨N₀, fun N hN' h1000 hEven => h2 N (hN N hN' h1000 hEven)⟩
