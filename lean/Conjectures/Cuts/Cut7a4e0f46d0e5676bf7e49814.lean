import Mathlib

-- child 1 zh: 对充分大的 6 的倍数 n，三个相邻偶目标之一具有中心素数表示。
-- child 1 en: For every sufficiently large n divisible by 6, one of the three adjacent even targets has a central prime representation.
-- child 2 zh: 对充分大的偶数 n ≡ 2 (mod 6)，三个相邻偶目标之一具有中心素数表示。
-- child 2 en: For every sufficiently large even n congruent to 2 modulo 6, one of the three adjacent even targets has a central prime representation.
-- child 3 zh: 对充分大的偶数 n ≡ 4 (mod 6)，三个相邻偶目标之一具有中心素数表示。
-- child 3 en: For every sufficiently large even n congruent to 4 modulo 6, one of the three adjacent even targets has a central prime representation.

theorem Conjectures.Cuts.Cut7a4e0f46d0e5676bf7e49814
    (h₀ : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → n % 6 = 0 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧
        |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2)
    (h₂ : ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n → Even n → n % 6 = 2 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧
        |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2)
    (h₄ : ∃ N₄ : ℕ, ∀ n : ℕ, N₄ ≤ n → Even n → n % 6 = 4 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧
        |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) :
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧
        |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) := by
  obtain ⟨N₀, hN₀⟩ := h₀
  obtain ⟨N₂, hN₂⟩ := h₂
  obtain ⟨N₄, hN₄⟩ := h₄
  refine ⟨max N₀ (max N₂ N₄), ?_⟩
  intro n hn heven
  have hmod : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 4 := by
    obtain ⟨k, hk⟩ := heven
    omega
  rcases hmod with h | h | h
  · exact hN₀ n ((le_max_left _ _).trans hn) heven h
  · exact hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) heven h
  · exact hN₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) heven h
