import Mathlib

/-!
Cut of `L-goldbach-cut-598fb96fc5c6a885fcb810bb` along the residue class of the target modulo four.

The one-sided lower bound for the real part of the deep-minor coefficient is split by the
two classes of even targets n = 0 mod 4 and n = 2 mod 4, whose singular series differ.

child 1 zh: 对充分大的 4 的倍数 n，深次弧主系数的实部有单侧线性下界。
child 1 en: For sufficiently large multiples of four, the real part of the deep-minor coefficient has the one-sided linear lower bound.

child 2 zh: 对充分大的 n ≡ 2 (mod 4)，深次弧主系数的实部有同一单侧线性下界。
child 2 en: For sufficiently large n congruent to two modulo four, the real part has the same one-sided linear lower bound.
-/

theorem Conjectures.Cuts.Cutd2134e6a95752656a1faa2b3
    (h₁ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℝ) (x14 : ℕ), (0 : ℝ) < x13 ∧ ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → (∃ (x16 : ℕ), x15 = (4 : ℕ) * x16) → -(x11 / (2 : ℝ)) * (↑x15 : ℝ) ≤ (x9 x15).re)
    (h₂ : have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℝ) (x14 : ℕ), (0 : ℝ) < x13 ∧ ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → (∃ (x16 : ℕ), x15 = (4 : ℕ) * x16 + (2 : ℕ)) → -(x11 / (2 : ℝ)) * (↑x15 : ℝ) ≤ (x9 x15).re) :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℝ) (x14 : ℕ), (0 : ℝ) < x13 ∧ ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → -(x11 / (2 : ℝ)) * (↑x15 : ℝ) ≤ (x9 x15).re := by
  classical
  dsimp only at h₁ h₂
  dsimp only
  intro e he
  obtain ⟨c1, N1, hc1, hN1⟩ := h₁ e he
  obtain ⟨c2, N2, hc2, hN2⟩ := h₂ e he
  refine ⟨min c1 c2, max N1 N2, lt_min hc1 hc2, ?_⟩
  intro n hn hne
  obtain ⟨k, hk⟩ := hne
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact hN1 n (le_trans (le_max_left _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩
  · exact hN2 n (le_trans (le_max_right _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩
