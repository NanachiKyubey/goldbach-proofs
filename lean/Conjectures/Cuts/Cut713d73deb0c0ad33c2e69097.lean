import Mathlib

-- child 1 zh: 在 GRH 下证明算术级数素数计数误差的单侧上界。
-- child 1 en: Under GRH prove the upper one-sided arithmetic-progression prime-counting error bound.
-- child 2 zh: 在 GRH 下证明算术级数素数计数误差的单侧下界。
-- child 2 en: Under GRH prove the lower one-sided arithmetic-progression prime-counting error bound.
-- This sign split only isolates routine work and does not address the small-modulus character-sum bottleneck noted in Discussion 5185.

theorem Conjectures.Cuts.Cut713d73deb0c0ad33c2e69097
    (hUpper : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
        ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
      ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ →
      let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) +
        6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂)
      ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
        (((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) -
          (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ) ≤
            c_pi * Real.sqrt x * Real.log x)
    (hLower : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) +
        ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
      ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ →
      let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) +
        6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂)
      ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
        -(c_pi * Real.sqrt x * Real.log x) ≤
          (((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) -
            (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2) + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)); ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ → let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂) + 6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂); ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d → |(((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ) - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)| ≤ c_pi * Real.sqrt x * Real.log x := by
  intro hGRH
  dsimp only
  intro X₂ hX₂
  intro x hx d a hd hdx ha
  exact abs_le.mpr ⟨hLower hGRH X₂ hX₂ x hx d a hd hdx ha,
    hUpper hGRH X₂ hX₂ x hx d a hd hdx ha⟩
