import Mathlib

-- child 1 zh: 对每个充分大偶数 n，存在满足指数和平方式界且使 n 减去该二次幂具有两素数表示的移位。
-- child 1 en: For every sufficiently large even n, an admissible binary shift makes the first shifted target a sum of two primes.
-- child 2 zh: 对充分大偶数 n，任何使第一个平移目标具有两素数表示的可容许指数，也使第二个相邻平移目标具有两素数表示。
-- child 2 en: For sufficiently large even n, every admissible exponent that works for the first shifted target also works for the adjacent shifted target.

theorem Conjectures.Cuts.Cut10b33f3edd1aa874551ccb37
    (h₁ : ∃ N : ℕ, ∀ n ≥ N, Even n →
      ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < ((Finset.range (n - 2^e + 1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (n - 2^e - p))).card)
    (h₂ : ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ e : ℕ,
      2 ≤ e → (2^e)^2 ≤ n →
      0 < ((Finset.range (n - 2^e + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n - 2^e - p))).card →
      0 < ((Finset.range (n + 2 - 2^e + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (n + 2 - 2^e - p))).card) :
    (let G := fun m : ℕ => ((Finset.range (m+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (m-p))).card;
      ∃ N : ℕ, ∀ n ≥ N, Even n → ∃ e : ℕ, 2 ≤ e ∧ (2^e)^2 ≤ n ∧
        0 < G (n-2^e) ∧ 0 < G (n+2-2^e)) := by
  dsimp only
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn heven
  obtain ⟨e, he2, hepow, hleft⟩ :=
    hN₁ n (le_trans (Nat.le_max_left N₁ N₂) hn) heven
  have hright := hN₂ n (le_trans (Nat.le_max_right N₁ N₂) hn) heven e he2 hepow hleft
  exact ⟨e, he2, hepow, hleft, hright⟩
