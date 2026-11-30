import Mathlib

/-!
Bridge for L-goldbach-cut-f792acea50a2537bef66fa14.

The frozen statement bounds the number of Goldbach exceptions in a long window (2H <= X) by
C H / (log X)^eps.  The bridge splits the window at X - H/2, asks for the same bound on each
half, and adds the two sides with twice the larger constant.
-/

-- child 1 zh: 长窗左半 (X−H, X−H/2] 上的例外计数不超过 C·H/(log X)^ε。
-- child 1 en: The exception count on the left half (X-H, X-H/2] is at most C H / (log X)^eps.

-- child 2 zh: 长窗右半 (X−H/2, X] 上的同一界。
-- child 2 en: The same bound on the right half (X-H/2, X].

theorem Conjectures.Cuts.Cut8c0a3f0b4814b9dcb439e7ae
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → (2 : ℕ) * x7 ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → (↑(({x13 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => x13 ≤ x6 - x7 / 2)).card : ℝ) ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → (2 : ℕ) * x7 ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → (↑(({x13 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => ¬ (x13 ≤ x6 - x7 / 2))).card : ℝ) ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → (2 : ℕ) * x7 ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card : ℝ) ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) := by
  intro e he
  obtain ⟨B₁, C₁, hB₁, hC₁, N₁, hT₁⟩ := h₁ e he
  obtain ⟨B₂, C₂, hB₂, hC₂, N₂, hT₂⟩ := h₂ e he
  refine ⟨max B₁ B₂, 2 * max C₁ C₂, lt_of_lt_of_le hB₁ (le_max_left B₁ B₂),
    mul_pos two_pos (lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)), max (max N₁ N₂) 3, ?_⟩
  intro X H hX hHleX hH2 hHhalf hbig
  have hX1 : N₁ ≤ X := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 3)) hX
  have hX2 : N₂ ≤ X := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 3)) hX
  have hX3 : (3 : ℕ) ≤ X := le_trans (le_max_right (max N₁ N₂) 3) hX
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h : Real.log (Real.exp 1) ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    rw [Real.log_exp] at h
    exact h
  have hX3r : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
  have hlogX : (1 : ℝ) ≤ Real.log (X : ℝ) := le_trans hlog3 (Real.log_le_log (by norm_num) hX3r)
  have hBb1 : Real.log (X : ℝ) ^ B₁ ≤ Real.log (X : ℝ) ^ max B₁ B₂ :=
    Real.rpow_le_rpow_of_exponent_le hlogX (le_max_left B₁ B₂)
  have hbig1 : ↑X ^ (7 / 120 : ℝ) * Real.log ↑X ^ B₁ ≤ ↑H := by
    have h := mul_le_mul_of_nonneg_left hBb1 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ))
    linarith
  have hBb2 : Real.log (X : ℝ) ^ B₂ ≤ Real.log (X : ℝ) ^ max B₁ B₂ :=
    Real.rpow_le_rpow_of_exponent_le hlogX (le_max_right B₁ B₂)
  have hbig2 : ↑X ^ (7 / 120 : ℝ) * Real.log ↑X ^ B₂ ≤ ↑H := by
    have h := mul_le_mul_of_nonneg_left hBb2 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (7 / 120 : ℝ))
    linarith
  have b1 := hT₁ X H hX1 hHleX hH2 hHhalf hbig1
  have b2 := hT₂ X H hX2 hHleX hH2 hHhalf hbig2
  have hsum := Finset.card_filter_add_card_filter_not (s := ({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))})) (fun x13 : ℕ => x13 ≤ X - H / 2)
  have hcardR : (↑({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).card : ℝ) = (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => x13 ≤ X - H / 2)).card : ℝ) + (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => ¬ (x13 ≤ X - H / 2))).card : ℝ) := by
    rw [← hsum]
    push_cast
    ring
  have hHnn : (0 : ℝ) ≤ (H : ℝ) := by positivity
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) ^ e := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Real.log (X : ℝ)) e
  have hdiv : (0 : ℝ) ≤ (H : ℝ) / Real.log (X : ℝ) ^ e := div_nonneg hHnn (le_of_lt hLpos)
  have b1' : (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => x13 ≤ X - H / 2)).card : ℝ) ≤ C₁ * ((H : ℝ) / Real.log (X : ℝ) ^ e) := by
    have h := b1
    rw [show C₁ * ↑H / Real.log ↑X ^ e = C₁ * ((H : ℝ) / Real.log (X : ℝ) ^ e) from by ring] at h
    exact h
  have b2' : (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => ¬ (x13 ≤ X - H / 2))).card : ℝ) ≤ C₂ * ((H : ℝ) / Real.log (X : ℝ) ^ e) := by
    have h := b2
    rw [show C₂ * ↑H / Real.log ↑X ^ e = C₂ * ((H : ℝ) / Real.log (X : ℝ) ^ e) from by ring] at h
    exact h
  rw [show (2 * max C₁ C₂) * ↑H / Real.log ↑X ^ e = (2 * max C₁ C₂) * ((H : ℝ) / Real.log (X : ℝ) ^ e) from by ring]
  calc (↑({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).card : ℝ) = (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => x13 ≤ X - H / 2)).card : ℝ) + (↑(({x13 ∈ Finset.Icc (X - H) X | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}).filter (fun x13 : ℕ => ¬ (x13 ≤ X - H / 2))).card : ℝ) := hcardR
    _ ≤ C₁ * ((H : ℝ) / Real.log (X : ℝ) ^ e) + C₂ * ((H : ℝ) / Real.log (X : ℝ) ^ e) := by linarith
    _ ≤ (2 * max C₁ C₂) * ((H : ℝ) / Real.log (X : ℝ) ^ e) := by
        have h1' : C₁ ≤ max C₁ C₂ := le_max_left _ _
        have h2' : C₂ ≤ max C₁ C₂ := le_max_right _ _
        nlinarith [hdiv, h1', h2']
