import Mathlib

-- child 1 zh: 存在起点 N₀，使每个 N ≥ N₀ 的偶数有六幂表示且两素数满足 p ≤ q（与冻结命题等价的有序版本）。
-- child 1 en: There is a threshold N₀ such that every even N ≥ N₀ has the six-power representation with p ≤ q (an ordered version, equivalent in truth to the frozen statement).
-- child 2 zh: 同一结论但把序关系反过来取 q ≤ p（交换两素数即得，真值与冻结命题相同）。
-- child 2 en: Same conclusion with the reversed ordering q ≤ p (obtained by swapping the two primes; equivalent in truth to the frozen statement).

theorem Conjectures.Cuts.Cuta6c1c852e5b8852df8ecdc1a
    (h₁ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ p ≤ q)
    (h₂ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1) ∧ q ≤ p) :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 6 → ℕ, N = p + q + ∑ i : Fin 6, 2 ^ (a i + 1)) := by
  obtain ⟨N₀, hN₀⟩ := h₁
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  obtain ⟨p, q, hp, hq, a, hrepr, hle⟩ := hN₀ N hN hEven
  exact ⟨p, q, hp, hq, a, hrepr⟩
