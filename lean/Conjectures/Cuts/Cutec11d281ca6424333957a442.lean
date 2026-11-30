import Mathlib

/-!
Bridge for L-goldbach-cut-51eeb0ffeb393e63e129c6b5.

The frozen statement asks for a positive number of prime pairs summing to twice a sixth power.
The bridge splits the task into a weighted positivity input (the logarithm-weighted pair sum is
positive for all large x2) and an extraction interface turning any such positivity into an honest
prime pair; the composition of the two gives the frozen count.
-/

-- child 1 zh: 解析输入：对充分大的 x2，二倍六次幂上的对数加权素对和为正。
-- child 1 en: Analytic input: the logarithm-weighted pair sum at twice a sixth power is positive.

-- child 2 zh: 提取接口：加权和为正时，真素对计数为正。
-- child 2 en: Extraction interface: positivity of the weighted sum yields a positive prime-pair count.

theorem Conjectures.Cuts.Cutec11d281ca6424333957a442
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → 0 < ∑ x5 ∈ (Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5), (if Nat.Prime x5 then Real.log (x5 : ℝ) else 0) * (if Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5) then Real.log (((2 : ℕ) * x2 ^ (6 : ℕ) - x5 : ℕ) : ℝ) else 0))
    (h₂ : ∀ (m : ℕ), 0 < ∑ x5 ∈ (Finset.range (m + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5), (if Nat.Prime x5 then Real.log (x5 : ℝ) else 0) * (if Nat.Prime (m - x5) then Real.log ((m - x5 : ℕ) : ℝ) else 0) → 0 < {x5 ∈ Finset.range (m + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (m - x5)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 → (0 : ℕ) < {x5 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x5)}.card) := by
  obtain ⟨X, hX⟩ := h₁
  exact ⟨X, fun x2 hx h8 => h₂ ((2 : ℕ) * x2 ^ (6 : ℕ)) (hX x2 hx h8)⟩
