import Mathlib

-- child 1 zh: 冻结的充分大六次幂两素数和表示，附加 p ≤ q 的次序。
-- child 1 en: The frozen large sixth-power two-prime representation with the ordering p ≤ q.
-- child 2 zh: 同一表示，附加相反的次序 q ≤ p。
-- child 2 en: Same representation with the reversed ordering q ≤ p.

theorem Conjectures.Cuts.Cuta7c12ac61ba69a0e193d96f5
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x5 ≤ x6)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ) ∧ x6 ≤ x5) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ x5 + x6 = (2 : ℕ) * x2 ^ (6 : ℕ)) := by
  obtain ⟨x1, hx1⟩ := h₁
  refine ⟨x1, ?_⟩
  intro x2 hx12 hlrg
  obtain ⟨p, q, hp, hq, hpq, hle⟩ := hx1 x2 hx12 hlrg
  exact ⟨p, q, hp, hq, hpq⟩
