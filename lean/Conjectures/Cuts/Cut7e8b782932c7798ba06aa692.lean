import Mathlib

-- child 1 zh: 光滑模数带（素因子均不超过 X^(3/10)）上的单模、单既约类误差界，显式权函数 X/(phi(q) log^(e+2) X)。
-- child 1 en: Single-modulus single-class error bound on the smooth band (all prime factors at most X^(3/10)), explicit weight X/(phi(q) log^(e+2) X).
-- child 2 zh: 该显式权函数在整条光滑模数带上的求和不超过 C X / log^e X。
-- child 2 en: The explicit weight sums to at most C X / log^e X over the whole smooth band.

theorem Conjectures.Cuts.Cut7e8b782932c7798ba06aa692
    (h₁ : ∀ (e : ℝ), 0 < e →
      ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        ∀ (q : ℕ), q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊ →
        ¬ Decidable.decide ((0 : ℕ) < (q.primeFactors.filter (fun p : ℕ => X ^ (3 : ℕ) < p ^ (10 : ℕ))).card) = Bool.true →
        ∀ a : ℕ, a.Coprime q →
          |∑ m ∈ Finset.Icc (1 : ℕ) X with m % q = a % q,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) m - (X : ℝ) / (q.totient : ℝ)| ≤
            (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (e + 2)))
    (h₂ : ∀ (e : ℝ), 0 < e →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        C * (X : ℝ) / Real.log (X : ℝ) ^ e ≥
          ∑ q ∈ Finset.Icc (⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊(X : ℝ) ^ (3 / 5 : ℝ)⌋₊,
            if ¬ Decidable.decide ((0 : ℕ) < (q.primeFactors.filter (fun p : ℕ => X ^ (3 : ℕ) < p ^ (10 : ℕ))).card) = Bool.true
              then (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (e + 2)) else 0)
    : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc (⌊(↑x1 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x1 : ℝ) ^ (3 / 5 : ℝ)⌋₊; have x2 : ℕ → ℕ → Bool := fun (x2 x3 : ℕ) => Decidable.decide ((0 : ℕ) < {x4 ∈ x3.primeFactors | x2 ^ (3 : ℕ) < x4 ^ (10 : ℕ)}.card); have x3 : ℕ → ℕ → ℕ → ℝ := fun (x3 x4 x5 : ℕ) => |∑ x6 ∈ Finset.Icc (1 : ℕ) x3 with x6 % x4 = x5 % x4, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6 - (↑x3 : ℝ) / (↑x4.totient : ℝ)|; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ) (x7 : ℕ), (0 : ℝ) < x6 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → ∃ (x10 : ℕ → ℝ), (∀ x11 ∈ {x12 ∈ x1 x8 | ¬x2 x8 x12 = Bool.true}, ∀ (x13 : ℕ), x13.Coprime x11 → x3 x8 x11 x13 ≤ x10 x11) ∧ ∑ x11 ∈ x1 x8 with ¬x2 x8 x11 = Bool.true, x10 x11 ≤ x6 * (↑x8 : ℝ) / Real.log (↑x8 : ℝ) ^ x4) := by
  classical
  dsimp only
  intro e he
  obtain ⟨N₁, hN₁⟩ := h₁ e he
  obtain ⟨C, hCpos, N₂, hN₂⟩ := h₂ e he
  refine ⟨C, max N₁ N₂, hCpos, ?_⟩
  intro X hX
  refine ⟨fun q => (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ) ^ (e + 2)), ?_, ?_⟩
  · intro q hq a ha
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    exact hN₁ X (le_trans (le_max_left N₁ N₂) hX) q hq1 hq2 a ha
  · rw [Finset.sum_filter]
    exact hN₂ X (le_trans (le_max_right N₁ N₂) hX)
