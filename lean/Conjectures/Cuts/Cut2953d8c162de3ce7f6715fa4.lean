import Mathlib

-- child 1 zh: 短窗左段（下界一侧）的哥猜例外数为幂节省。
-- child 1 en: Power-saving Goldbach exceptions on the lower part of each short window.
-- child 2 zh: 短窗右段（上界一侧）的哥猜例外数为幂节省。
-- child 2 en: Power-saving Goldbach exceptions on the upper part of each short window.

theorem Conjectures.Cuts.Cut2953d8c162de3ce7f6715fa4
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120 + ε) < (H:ℝ) → ((((Finset.Icc (X-H) (X - H/3)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)^(1-δ))
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120 + ε) < (H:ℝ) → ((((Finset.Icc (X - H/3 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)^(1-δ)) :
    (∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ N : ℕ, ∀ X H : ℕ, N ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120 + ε) < (H:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)^(1-δ)) := by
  classical
  intro ε hε
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, N₁, hT₁⟩ := h₁ ε hε
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, N₂, hT₂⟩ := h₂ ε hε
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, max (max N₁ N₂) 1, ?_⟩
  intro X H hN hHX hHbig
  have hX1n : 1 ≤ X := le_trans (le_max_right (max N₁ N₂) 1) hN
  have hN1 : N₁ ≤ X := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) 1)) hN
  have hN2 : N₂ ≤ X := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) 1)) hN
  have b1 := hT₁ X H hN1 hHX hHbig
  have b2 := hT₂ X H hN2 hHX hHbig
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX1n
  have hcpos : (0:ℝ) ≤ (7:ℝ)/120 + ε := by linarith
  have hp1 : (1:ℝ) ≤ (X:ℝ)^((7:ℝ)/120 + ε) := Real.one_le_rpow hX1 hcpos
  have hH1 : (1:ℝ) ≤ (H:ℝ) := le_trans hp1 (le_of_lt hHbig)
  have hunion : Finset.Icc (X-H) X = Finset.Icc (X-H) (X - H/3) ∪ Finset.Icc (X - H/3 + 1) X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (X-H) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) = (Finset.Icc (X-H) (X - H/3)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) ∪ (Finset.Icc (X - H/3 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc (X-H) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card ≤ ((Finset.Icc (X-H) (X - H/3)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card + ((Finset.Icc (X - H/3 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc (X-H) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ (((Finset.Icc (X-H) (X - H/3)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) + (((Finset.Icc (X - H/3 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (H:ℝ)^(1-δ₁) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (H:ℝ)^(1-δ₂) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc (X-H) (X - H/3)).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₁*(H:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁))
  have c2 : (((Finset.Icc (X - H/3 + 1) X).filter (fun n : ℕ => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₂*(H:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂))
  have hid : (C₁ + C₂)*(H:ℝ)^(1-min δ₁ δ₂) = C₁*(H:ℝ)^(1-min δ₁ δ₂) + C₂*(H:ℝ)^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
