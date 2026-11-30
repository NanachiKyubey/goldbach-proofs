import Mathlib

-- child 1 zh: 下段八乘十的九次方到十的十次方，小模数上界成立。
-- child 1 en: Lower segment from eight times ten to the ninth up to ten to the tenth.
-- child 2 zh: 上段十的十次方到十的十二次方，同一上界成立。
-- child 2 en: Upper segment above ten to the tenth up to ten to the twelfth.

theorem Conjectures.Cuts.Cute282df3176a7c78479f7422a
    (h1 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (10000000000 : ℕ) → ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3))
    (h2 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → (10000000000 : ℕ) < x3 → x3 ≤ (1000000000000 : ℕ) → ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x1 ≤ (15 : ℕ) → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → x3 ≤ (1000000000000 : ℕ) → ∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro x1 x2 x3 ha hb hc hd he hf hg
  by_cases h : x3 ≤ (10000000000 : ℕ)
  · exact h1 x1 x2 x3 ha hb hc hd he hf h
  · exact h2 x1 x2 x3 ha hb hc hd he hf (by omega) hg
