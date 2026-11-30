import Mathlib

-- child 1 zh: 奇指标上三元二幂平移计数的二阶矩不超过 3 X (log₂X)^6。
-- child 1 en: The second moment over odd indices of the triple double-power shift count is at most 3 X times the sixth power of the floor log base two of X.
-- child 2 zh: 同一计数在奇指标上的一阶矩至少为 X (log₂X)^3，即均值不低于中心值二倍 (log₂X)^3。
-- child 2 en: The first moment over odd indices of that count is at least X times the cube of the floor log base two of X, the mean lower bound set by twice that cube.
-- Reason: The centred second moment separates as second moment minus twice the centre times the first moment plus the centre squared times the number of odd indices below X, and that count is exactly X over 2.

set_option maxHeartbeats 800000 in
theorem Conjectures.Cuts.Cut6bc1f9142f3b88a15c0539ce
    (h₁ : ∃ (X₀ : ℕ), ∀ (X : ℕ), X₀ ≤ X → Even X →
      ∑ k ∈ Finset.range (X + 1) with Odd k,
        (∑ a ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
          ∑ b ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
            ∑ c ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
              (if Nat.Prime (k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) then
                 Real.log ↑(k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) else (0 : ℝ))) ^ 2
        ≤ 3 * (X : ℝ) * ((Nat.log (2 : ℕ) X : ℕ) : ℝ) ^ 6)
    (h₂ : ∃ (X₀ : ℕ), ∀ (X : ℕ), X₀ ≤ X → Even X →
      ∑ k ∈ Finset.range (X + 1) with Odd k,
        (∑ a ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
          ∑ b ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
            ∑ c ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
              (if Nat.Prime (k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) then
                 Real.log ↑(k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) else (0 : ℝ)))
        ≥ (X : ℝ) * ((Nat.log (2 : ℕ) X : ℕ) : ℝ) ^ 3) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ); ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with Odd x7, (x2 x4 x7 - (2 : ℝ) * ↑(x1 x4) ^ (3 : ℕ)) ^ (2 : ℕ) ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * (2 : ℝ) * ↑x4 * ↑(x1 x4) ^ (6 : ℕ)) := by
  classical
  dsimp only
  obtain ⟨N₁, H₁⟩ := h₁
  obtain ⟨N₂, H₂⟩ := h₂
  refine ⟨max (max N₁ N₂) 4, ?_⟩
  intro X hX hev
  have hXN₁ : N₁ ≤ X := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 4)) hX
  have hXN₂ : N₂ ≤ X := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 4)) hX
  have hA := H₁ X hXN₁ hev
  have hB := H₂ X hXN₂ hev
  have hcard : (((Finset.range (X + 1)).filter Odd).card : ℝ) = (X : ℝ) / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, X = m + m := hev
    have himg : (Finset.range (m + m + 1)).filter Odd
        = (Finset.range m).image (fun j : ℕ => j + j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Odd]
      constructor
      · rintro ⟨hk, j, hj⟩
        exact ⟨j, by omega, by omega⟩
      · rintro ⟨j, hj, hk⟩
        exact ⟨by omega, j, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => by omega)]
    simp
  have hsquare : ∀ (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ),
      (∑ k ∈ s, (f k - c) ^ 2)
        = (∑ k ∈ s, (f k) ^ 2) - 2 * c * (∑ k ∈ s, f k) + c ^ 2 * ((s.card : ℕ) : ℝ) := by
    intro s f c
    have hpt : ∀ k ∈ s, (f k - c) ^ 2 = (f k) ^ 2 - 2 * c * f k + c ^ 2 := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hid := hsquare ((Finset.range (X + 1)).filter Odd)
      (fun k : ℕ => ∑ a ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
          ∑ b ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
            ∑ c ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X),
              (if Nat.Prime (k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) then
                 Real.log ↑(k - ((2 : ℕ) ^ a + (2 : ℕ) ^ b + (2 : ℕ) ^ c)) else (0 : ℝ)))
      (2 * ((Nat.log (2 : ℕ) X : ℕ) : ℝ) ^ 3)
  have step : ∀ (S₁ S₂ L : ℝ), 0 ≤ L → S₂ ≤ 3 * (X : ℝ) * L ^ 6 → (X : ℝ) * L ^ 3 ≤ S₁ →
      S₂ - 2 * (2 * L ^ 3) * S₁ + (2 * L ^ 3) ^ 2 * ((X : ℝ) / 2)
        ≤ ((1 : ℝ) - (1 / 2 : ℝ)) * 2 * (X : ℝ) * L ^ 6 := by
    intro S₁ S₂ L hL hS₂ hS₁
    have hLL : (0 : ℝ) ≤ L * L := mul_nonneg hL hL
    have hL3 : (0 : ℝ) ≤ L ^ 3 := by nlinarith [hL, hLL]
    have hpos : (0 : ℝ) ≤ 2 * L ^ 3 := by linarith
    have hb : (2 * L ^ 3) * ((X : ℝ) * L ^ 3) ≤ (2 * L ^ 3) * S₁ :=
      mul_le_mul_of_nonneg_left hS₁ hpos
    have e1 : (2 * L ^ 3) ^ 2 = 4 * L ^ 6 := by ring
    have e2 : 2 * (2 * L ^ 3) * ((X : ℝ) * L ^ 3) = 4 * (X : ℝ) * L ^ 6 := by ring
    have e3 : 4 * L ^ 6 * ((X : ℝ) / 2) = 2 * (X : ℝ) * L ^ 6 := by ring
    nlinarith [hS₂, hb, e1, e2, e3]
  rw [hid, hcard]
  exact step _ _ _ (by positivity) hA hB
