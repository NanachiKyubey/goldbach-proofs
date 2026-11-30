import Mathlib

-- child 1 en: Frey height bound at level seven on coprime triples when the eighth power of the sum is at most the fifteenth power of the radical.
-- child 1 zh: 当三元组和的八次方不超过根积的十五次方时，建立水平 7 下的统一 Frey 高度上界。
-- child 2 en: Frey height bound at level seven on exceptional coprime triples whose radical fifteenth power is strictly below the eighth power of the sum.
-- child 2 zh: 对根积十五次方严格小于三元组和八次方的例外互素三元组，建立水平 7 下的统一 Frey 高度上界。

theorem Conjectures.Cuts.Cut8344f96ee7eb0c1e943f4c70
    (h_sub : ∃ (K : ℝ), ∀ (a b : ℕ), (0 : ℕ) < a → (0 : ℕ) < b → Nat.Coprime a b →
      (a + b) ^ (8 : ℕ) ≤ ((a * b * (a + b)).primeFactors.prod id) ^ (15 : ℕ) →
      Real.log ((16 : ℝ) * ((a : ℝ) ^ (2 : ℕ) + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ (2 : ℕ))) / (2 : ℝ) ≤
        (15 / 8 : ℝ) * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + K)
    (h_exc : ∃ (K : ℝ), ∀ (a b : ℕ), (0 : ℕ) < a → (0 : ℕ) < b → Nat.Coprime a b →
      ((a * b * (a + b)).primeFactors.prod id) ^ (15 : ℕ) < (a + b) ^ (8 : ℕ) →
      Real.log ((16 : ℝ) * ((a : ℝ) ^ (2 : ℕ) + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ (2 : ℕ))) / (2 : ℝ) ≤
        (15 / 8 : ℝ) * Real.log ↑((a * b * (a + b)).primeFactors.prod id) + K) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id;
      let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)));
      ∃ K : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
        Real.log (16 * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2)) / 2 ≤ (15 / 8 : ℝ) * r a b + K) := by
  dsimp only
  obtain ⟨K1, h1⟩ := h_sub
  obtain ⟨K2, h2⟩ := h_exc
  refine ⟨max K1 K2, fun a b ha hb hcop => ?_⟩
  rcases le_or_gt ((a + b) ^ 8) (((a * b * (a + b)).primeFactors.prod id) ^ 15) with hle | hgt
  · have hb1 := h1 a b ha hb hcop hle
    linarith [le_max_left K1 K2]
  · have hb2 := h2 a b ha hb hcop hgt
    linarith [le_max_right K1 K2]
