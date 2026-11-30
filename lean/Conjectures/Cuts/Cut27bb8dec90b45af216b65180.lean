import Mathlib

-- child 1 zh: 对每个素数边长 p > B，抛物构造给出满足 (3/2+d)p 的合法点集（一致性按 p 统一）。
-- child 1 en: For every prime side length p > B the parabola construction yields a valid set of size at least (3/2+d)p.
-- child 2 zh: 素数在任意界以上存在。
-- child 2 en: Primes exist above every bound.
theorem Conjectures.Cuts.Cut27bb8dec90b45af216b65180
    (h₁ : (let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ)));
      ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∀ p : ℕ, B < p → Nat.Prime p → ∃ S : Finset (ℕ × ℕ), valid p S ∧ (3/2+d)*(p:ℝ) ≤ (S.card:ℝ)))
    (h₂ : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p)
    : (let valid := fun (n : ℕ) (S : Finset (ℕ × ℕ)) => (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ((b.1 : ℤ) - (a.1 : ℤ)) * ((c.2 : ℤ) - (a.2 : ℤ)) ≠ ((b.2 : ℤ) - (a.2 : ℤ)) * ((c.1 : ℤ) - (a.1 : ℤ))); ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ), valid n S ∧ (3/2+d)*(n:ℝ) ≤ (S.card:ℝ)) := by
  dsimp only [] at h₁ ⊢
  obtain ⟨d, hdpos, hd⟩ := h₁
  refine ⟨d, hdpos, fun B => ?_⟩
  obtain ⟨p, hpB, hpp⟩ := h₂ B
  exact ⟨p, hpB, hd B p hpB hpp⟩
