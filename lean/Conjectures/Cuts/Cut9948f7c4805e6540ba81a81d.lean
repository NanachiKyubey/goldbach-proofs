import Mathlib

-- child 1 zh: 任意可容许三元组都可通过减去其最小元素平移为含 0 的可容许三元组。
-- child 1 en: Every admissible triple of natural numbers translates by subtracting its minimum to an admissible triple containing zero.
-- child 2 zh: 对任意含 0 的可容许三元组，存在无穷多平移使其中至少两个元素同时为素数。
-- child 2 en: Every admissible triple containing zero has arbitrarily large translates containing at least two primes.

theorem Conjectures.Cuts.Cut9948f7c4805e6540ba81a81d
    (h₁ : ∀ H : Finset ℕ, H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, Nat.mod h p ≠ r) →
      ∃ m : ℕ, ∃ H' : Finset ℕ, 0 ∈ H' ∧ H'.card = 3 ∧
        (∀ x ∈ H', x + m ∈ H) ∧
        (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ x ∈ H', Nat.mod x p ≠ r))
    (h₂ : ∀ H : Finset ℕ, 0 ∈ H → H.card = 3 →
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, Nat.mod h p ≠ r) →
      ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) : (∀ H : Finset ℕ, H.card = 3 → (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) → ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n+a) ∧ Nat.Prime (n+b)) := by
  intro H hcard hadm B
  obtain ⟨m, H', h0, hcard', hshift, hadm'⟩ := h₁ H hcard hadm
  obtain ⟨n', hn', a', ha', b', hb', hab', hpa', hpb'⟩ := h₂ H' h0 hcard' hadm' (B + m)
  refine ⟨n' - m, by omega, a' + m, hshift a' ha', b' + m, hshift b' hb', by omega, ?_, ?_⟩
  · have heq : n' - m + (a' + m) = n' + a' := by omega
    rw [heq]
    exact hpa'
  · have heq : n' - m + (b' + m) = n' + b' := by omega
    rw [heq]
    exact hpb'
