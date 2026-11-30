import Mathlib

-- child 1 en: Uniform Frey-height bound at every prime level at least seven on coprime triples whose sum is at most the radical.
-- child 1 zh: 对三元组和不超过根积的互素三元组，在所有不小于 7 的素数水平上建立统一 Frey 高度上界。
-- child 2 en: Uniform Frey-height bound at every prime level at least seven on high-quality coprime triples whose radical is strictly below the sum.
-- child 2 zh: 对根积严格小于三元组和的高品质互素三元组，在所有不小于 7 的素数水平上建立统一 Frey 高度上界。

theorem Conjectures.Cuts.Cut4da75811bd18cd8eac9cf83f
    (h_sub : ∀ (l : ℕ), l.Prime → (7 : ℕ) ≤ l → ∃ (K : ℝ), ∀ (a b : ℕ), (0 : ℕ) < a → (0 : ℕ) < b → Nat.Coprime a b →
      a + b ≤ (a * b * (a + b)).primeFactors.prod id →
      Real.log ((16 : ℝ) * ((a : ℝ) ^ (2 : ℕ) + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ (2 : ℕ))) / (2 : ℝ) ≤
        ((1 : ℝ) + (4 : ℝ) * (l : ℝ) / (((l : ℝ) - (3 : ℝ)) * ((l : ℝ) + (1 : ℝ)))) *
          Real.log ↑((a * b * (a + b)).primeFactors.prod id) + K)
    (h_high : ∀ (l : ℕ), l.Prime → (7 : ℕ) ≤ l → ∃ (K : ℝ), ∀ (a b : ℕ), (0 : ℕ) < a → (0 : ℕ) < b → Nat.Coprime a b →
      (a * b * (a + b)).primeFactors.prod id < a + b →
      Real.log ((16 : ℝ) * ((a : ℝ) ^ (2 : ℕ) + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ (2 : ℕ))) / (2 : ℝ) ≤
        ((1 : ℝ) + (4 : ℝ) * (l : ℝ) / (((l : ℝ) - (3 : ℝ)) * ((l : ℝ) + (1 : ℝ)))) *
          Real.log ↑((a * b * (a + b)).primeFactors.prod id) + K) :
    (let rad := fun (n : ℕ) => n.primeFactors.prod id;
      let r := fun (a b : ℕ) => Real.log (rad (a * b * (a + b)));
      ∀ l : ℕ, l.Prime → 7 ≤ l → ∃ K : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
        Real.log (16 * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2)) / 2 ≤ (1 + 4 * (l : ℝ) / (((l : ℝ) - 3) * (l + 1))) * r a b + K) := by
  dsimp only
  intro l hl h7
  obtain ⟨K1, h1⟩ := h_sub l hl h7
  obtain ⟨K2, h2⟩ := h_high l hl h7
  refine ⟨max K1 K2, fun a b ha hb hcop => ?_⟩
  rcases le_or_gt (a + b) ((a * b * (a + b)).primeFactors.prod id) with hle | hgt
  · have hb1 := h1 a b ha hb hcop hle
    linarith [le_max_left K1 K2]
  · have hb2 := h2 a b ha hb hcop hgt
    linarith [le_max_right K1 K2]
