import Mathlib

/- L-goldbach-cut-1a48fa1ee6c0b5b7e670fcb6, module Conjectures.Cuts.Cuta91b6fe5fcedab18cbfc351c.
   child 1 zh: 素数奇模数、区间下半段（不超过十的十一次幂）上，psi 误差不超过 4 倍平方根。
   child 1 en: Prime odd moduli on the lower half interval give psi error at most four square roots.
   child 2 zh: 素数奇模数、区间上半段（超过十的十一次幂）上，psi 误差不超过 4 倍平方根。
   child 2 en: Prime odd moduli on the upper half interval give psi error at most four square roots.
   child 3 zh: 合数奇模数、区间下半段（不超过十的十一次幂）上，psi 误差不超过 4 倍平方根。
   child 3 en: Composite odd moduli on the lower half interval give psi error at most four square roots.
   child 4 zh: 合数奇模数、区间上半段（超过十的十一次幂）上，psi 误差不超过 4 倍平方根。
   child 4 en: Composite odd moduli on the upper half interval give psi error at most four square roots.
   The parent ranges over odd moduli and over the whole interval, so the four children cover it
   by splitting twice: first on primality of the modulus, then on which half of the interval holds. -/

theorem Conjectures.Cuts.Cuta91b6fe5fcedab18cbfc351c
    (h₁ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)
    (h₂ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)
    (h₃ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬ Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3)
    (h₄ : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬ Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  intro x1 x2 x3 h3 h52 hodd hlt hcop hlow hhigh
  by_cases hp : Nat.Prime x1
  · by_cases hu : x3 ≤ (10 : ℕ) ^ (11 : ℕ)
    · exact h₁ x1 x2 x3 h3 h52 hodd hp hlt hcop hlow hu
    · exact h₂ x1 x2 x3 h3 h52 hodd hp hlt hcop hlow (Nat.lt_of_not_le hu) hhigh
  · by_cases hu : x3 ≤ (10 : ℕ) ^ (11 : ℕ)
    · exact h₃ x1 x2 x3 h3 h52 hodd hp hlt hcop hlow hu
    · exact h₄ x1 x2 x3 h3 h52 hodd hp hlt hcop hlow (Nat.lt_of_not_le hu) hhigh
