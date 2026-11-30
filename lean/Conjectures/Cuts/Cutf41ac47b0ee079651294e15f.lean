import Mathlib

-- child 1 zh: 左半段 [n, 3n/2]：移位积分实部不超过对角项加 εn/2 的 m 至少有 (2/ε²)·n^(3/4) 个。门槛 n^(3/4) 远小于半段长度 n/2。
-- child 1 en: Left half [n, 3n/2]: at least (2/ε²)·n^(3/4) shifts m have shifted-integral real part at most the diagonal term plus εn/2. The threshold n^(3/4) is far below the half-length n/2.
-- child 2 zh: 右半段 (3n/2, 2n]：同样的移位至少有 (2/ε²)·n^(3/4) 个。两段相加给出原题的 (4/ε²)·n^(3/4)。
-- child 2 en: Right half (3n/2, 2n]: at least (2/ε²)·n^(3/4) such shifts as well. The two halves add up to the parent's (4/ε²)·n^(3/4).

theorem Conjectures.Cuts.Cutf41ac47b0ee079651294e15f
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (2 : ℝ) / x11 ^ (2 : ℕ) * (↑x14 : ℝ) ^ (3 / 4 : ℝ) ≤ (↑{x17 ∈ Finset.Icc x14 ((3 : ℕ) * x14 / (2 : ℕ)) | (x10 x14 x17).re ≤ (x9 x14).re + x11 / (2 : ℝ) * (↑x14 : ℝ)}.card : ℝ))
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (2 : ℝ) / x11 ^ (2 : ℕ) * (↑x14 : ℝ) ^ (3 / 4 : ℝ) ≤ (↑{x17 ∈ Finset.Icc ((3 : ℕ) * x14 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x14) | (x10 x14 x17).re ≤ (x9 x14).re + x11 / (2 : ℝ) * (↑x14 : ℝ)}.card : ℝ)) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℕ), ∀ (x14 : ℕ), x13 ≤ x14 → Even x14 → (4 : ℝ) / x11 ^ (2 : ℕ) * (↑x14 : ℝ) ^ (3 / 4 : ℝ) ≤ (↑{x17 ∈ Finset.Icc x14 ((2 : ℕ) * x14) | (x10 x14 x17).re ≤ (x9 x14).re + x11 / (2 : ℝ) * (↑x14 : ℝ)}.card : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨N₁, k₁⟩ := h₁ ε hε
  obtain ⟨N₂, k₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, fun n hn hev => ?_⟩
  have b₁ := k₁ n (le_trans (le_max_left _ _) hn) hev
  have b₂ := k₂ n (le_trans (le_max_right _ _) hn) hev
  have e : (4 : ℝ) / ε ^ (2 : ℕ) * (n : ℝ) ^ (3 / 4 : ℝ)
      = (2 : ℝ) / ε ^ (2 : ℕ) * (n : ℝ) ^ (3 / 4 : ℝ) + (2 : ℝ) / ε ^ (2 : ℕ) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
  rw [e]
  refine le_trans (by exact add_le_add b₁ b₂) ?_
  norm_cast
  rw [← Finset.card_union_of_disjoint ?_]
  · apply Finset.card_le_card
    intro m hm
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
    · rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hm.1.2⟩, hm.2⟩
  · rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    omega
