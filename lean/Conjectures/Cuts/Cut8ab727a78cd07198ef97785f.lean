import Mathlib

/-!
Bridge for L-goldbach-cut-8a750399e442fdf80c7a5682.

The frozen statement bounds the number of Chen-type representations in the central window by
(16/25) of the sieve volume.  The bridge splits the counted set by whether the semiprime is at
most n/2, asks for (8/25) of the volume on each half, and adds the two cardinalities.
-/

-- child 1 zh: 半窗左半（m ≤ n/2）的表示数不超过体积的 8/25。
-- child 1 en: The representations with m at most n/2 are at most 8/25 of the volume.

-- child 2 zh: 半窗右半（m > n/2）的表示数同样不超过 8/25。
-- child 2 en: The representations with m above n/2 are at most 8/25 of the volume.

theorem Conjectures.Cuts.Cut8ab727a78cd07198ef97785f
    (h₁ : ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑(((({x4 ∈ Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ)) | ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (x6 - x10)))).filter (fun x10 : ℕ => x10 ≤ x6 / 2)).card : ℝ) ≤ (8 / 25 : ℝ) * ((↑(Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ))).card : ℝ) * (↑x6.totient : ℝ) / (↑x6 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x6.sqrt) with ¬x5 ∣ x6, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))))
    (h₂ : ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑(((({x4 ∈ Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ)) | ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (x6 - x10)))).filter (fun x10 : ℕ => ¬ (x10 ≤ x6 / 2))).card : ℝ) ≤ (8 / 25 : ℝ) * ((↑(Finset.Icc ((x6 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x6 / (3 : ℕ))).card : ℝ) * (↑x6.totient : ℝ) / (↑x6 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x6.sqrt) with ¬x5 ∣ x6, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)))) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑{x10 ∈ x3 x6 | Nat.Prime (x6 - x10)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6) := by
  obtain ⟨N₁, hT₁⟩ := h₁
  obtain ⟨N₂, hT₂⟩ := h₂
  refine ⟨max N₁ N₂, fun n hn h12 he => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have b1 := hT₁ n hn1 h12 he
  have b2 := hT₂ n hn2 h12 he
  have hsum := Finset.card_filter_add_card_filter_not (s := ((({x4 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) | ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (n - x10))))) (fun x10 : ℕ => x10 ≤ n / 2)
  have hcardR : (↑((({x4 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) | ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (n - x10)))).card : ℝ) = (↑((((({x4 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) | ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (n - x10)))).filter (fun x10 : ℕ => x10 ≤ n / 2))).card : ℝ) + (↑(((({x4 ∈ Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ)) | ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}).filter (fun x10 : ℕ => Nat.Prime (n - x10)))).filter (fun x10 : ℕ => ¬ (x10 ≤ n / 2))).card : ℝ) := by
    rw [← hsum]
    push_cast
    ring
  rw [hcardR]
  linarith
