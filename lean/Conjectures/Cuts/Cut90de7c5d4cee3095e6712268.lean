import Mathlib

/-!
Bridge for L-goldbach-cut-6ac670cba2f0ee02c5dadb0f.

The frozen statement asks for a positive density of good targets in a logarithmic window:
at least one plus a positive multiple of (log x2)^2 of the integers in (x2, x2 + 123 (log x2)^2]
must be sums of two odd primes.  The bridge splits that set of good targets by whether the target
is at most x2 + 60 or not, asks for the same shape of lower bound on each half, and adds the two
cardinalities.
-/

-- child 1 zh: 窗口前段（x4 ≤ x2 + 60）的好目标至少 1 + ⌊x1 (log x2)^2⌋ 个。
-- child 1 en: At least 1 + floor(x1 (log x2)^2) good targets lie in the first part of the window.

-- child 2 zh: 窗口其余部分（x4 > x2 + 60）的好目标同样至少 1 + ⌊x1 (log x2)^2⌋ 个。
-- child 2 en: The same lower bound holds on the rest of the window.

theorem Conjectures.Cuts.Cut90de7c5d4cee3095e6712268
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊x1 * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ (({x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}).filter (fun x4 : ℕ => x4 ≤ x2 + 60)).card)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊x1 * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ (({x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}).filter (fun x4 : ℕ => ¬ (x4 ≤ x2 + 60))).card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (1000000 : ℕ) ≤ x2 →
      (1 : ℕ) + ⌊x1 * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ {x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}.card) := by
  classical
  obtain ⟨x1a, hx1a, hA⟩ := h₁
  obtain ⟨x1b, hx1b, hB⟩ := h₂
  refine ⟨min x1a x1b, lt_min hx1a hx1b, fun x2 hx2 => ?_⟩
  have ha := hA x2 hx2
  have hb := hB x2 hx2
  have hL : (0 : ℝ) ≤ Real.log (↑x2 : ℝ) ^ (2 : ℕ) := by positivity
  have hmina : min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ) ≤ x1a * Real.log (↑x2 : ℝ) ^ (2 : ℕ) := by
    have : min x1a x1b ≤ x1a := min_le_left _ _
    exact mul_le_mul_of_nonneg_right this hL
  have hminb : min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ) ≤ x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ) := by
    have : min x1a x1b ≤ x1b := min_le_right _ _
    exact mul_le_mul_of_nonneg_right this hL
  have hfa : ⌊min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ ⌊x1a * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ :=
    Nat.floor_mono hmina
  have hfb : ⌊min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ ⌊x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ :=
    Nat.floor_mono hminb
  have ha' : (1 : ℕ) + ⌊min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ (({x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}).filter (fun x4 : ℕ => x4 ≤ x2 + 60)).card := le_trans (Nat.add_le_add_left hfa 1) ha
  have hb' : (1 : ℕ) + ⌊min x1a x1b * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ ≤ (({x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card}).filter (fun x4 : ℕ => ¬ (x4 ≤ x2 + 60))).card := le_trans (Nat.add_le_add_left hfb 1) hb
  have hsum := Finset.card_filter_add_card_filter_not (s := ({x4 ∈ Finset.Ioc x2 ⌊(↑x2 : ℝ) + (123 : ℝ) * Real.log (↑x2 : ℝ) ^ (2 : ℕ)⌋₊ | (0 : ℕ) < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x5 ∧ Odd x5 ∧ Nat.Prime (x4 - x5) ∧ Odd (x4 - x5)}.card})) (fun x4 : ℕ => x4 ≤ x2 + 60)
  omega
