import Mathlib

/-!
# Cut for L-goldbach-shifted-prime-pair-sieve-566

Range-restriction decomposition of the uniform prime-difference sieve bound,
following the same pattern as the accepted cuts on
`L-goldbach-finite-minor-fixed-105-dstar`,
`L-goldbach-finite-weighted-sieve-two-factor-dstar` and
`L-goldbach-exception-four-sevenths-negative-energy` (discussion #4867):
split the universal quantifier over `N` at an explicit threshold `10^12`.
The two halves are independent closed statements; the parent follows by
taking the maximum of the two thresholds and a `by_cases` on `N ≤ 10^12`.

* child 1: the sieve bound on the finite initial range `N ≤ 10^12`,
* child 2: the sieve bound on the large range `10^12 < N`.
-/

-- child 1 zh: 有限初始段上的一致筛上界：对任意 ε>0，存在 N₀，使所有 N₀≤N≤10^12 与 0<h<N 都满足常数 5.66 的素数差对上界（保留局部奇异因子与 ε 损失）。
-- child 1 en: Uniform sieve bound on the finite initial range: for every ε>0 there is N₀ such that all N₀≤N≤10^12 and 0<h<N satisfy the 5.66 prime-difference bound, with the local singular factor and epsilon loss retained.
-- child 2 zh: 大区间上的一致筛上界：对任意 ε>0，存在 N₀，使所有 max(N₀,10^12)<N 与 0<h<N 都满足同一上界。该段对应筛法的渐近主项，是解析输入所在。
-- child 2 en: Uniform sieve bound on the large range: for every ε>0 there is N₀ such that all max(N₀,10^12)<N and 0<h<N satisfy the same bound; this is the asymptotic range carrying the analytic input.

theorem Conjectures.Cuts.Cut9d85113a7d7c8d58028e31c2
    (h₁ : (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → N ≤ 10 ^ 12 → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2))
    (h₂ : (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → 10 ^ 12 < N → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2)) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1; ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N h : ℕ, N₀ ≤ N → 0 < h → h < N → let pairs := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ p+h ≤ N ∧ Nat.Prime (p+h)); let localFactor : ℝ := ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (pairs.card : ℝ) ≤ ((283/50 : ℝ)+ε)*C₀*(N : ℝ)*localFactor/(Real.log (N : ℝ))^2) := by
  intro C₀ ε hε
  obtain ⟨N₁, hc₁⟩ := h₁ ε hε
  obtain ⟨N₂, hc₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, ?_⟩
  intro N h hN hpos hhN
  by_cases hle : N ≤ 10 ^ 12
  · exact hc₁ N h (le_trans (le_max_left _ _) hN) hle hpos hhN
  · exact hc₂ N h (le_trans (le_max_right _ _) hN) (not_le.mp hle) hpos hhN
