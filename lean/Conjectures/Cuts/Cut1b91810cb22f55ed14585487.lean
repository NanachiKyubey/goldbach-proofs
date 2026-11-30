import Mathlib

-- child 1 zh: 存在起点 N₀，使每个 N ≥ N₀ 的偶数有五幂表示且两素数满足 p ≤ q（与冻结命题等价的有序版本）。
-- child 1 en: There is a threshold N₀ such that every even N ≥ N₀ has the five-power representation with p ≤ q (an ordered version, equivalent in truth to the frozen statement).
-- child 2 zh: 同一结论但序关系取反 q ≤ p（交换两素数即得，真值不变）。
-- child 2 en: Same conclusion with the reversed ordering q ≤ p (obtained by swapping the two primes; equivalent in truth to the frozen statement).

theorem Conjectures.Cuts.Cut1b91810cb22f55ed14585487
    (h₁ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1) ∧ p ≤ q)
    (h₂ : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1) ∧ q ≤ p) :
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 5 → ℕ, N = p + q + ∑ i : Fin 5, 2 ^ (a i + 1)) := by
  obtain ⟨N₀, hN₀⟩ := h₁
  refine ⟨N₀, ?_⟩
  intro N hN hEven
  obtain ⟨p, q, hp, hq, a, hrepr, hle⟩ := hN₀ N hN hEven
  exact ⟨p, q, hp, hq, a, hrepr⟩
