import Mathlib

-- child 1 zh: 开放带中由模数 q 取得 B 的子情形，即 N*|x-a/q| <= 1：需证 2*norm(S) <= N^eta*N/sqrt(q)，其中 N^(9/20) < q。
-- child 1 en: The part of the open band where the modulus q realises B, that is N*|x-a/q| <= 1: prove 2*norm(S) <= N^eta*N/sqrt(q) for N^(9/20) < q.
-- child 2 zh: 开放带中由 q*N*|x-a/q| 取得 B 的子情形，即 N*|x-a/q| >= 1：需证 2*norm(S) <= N^eta*N/sqrt(q*N*|x-a/q|)，其中 N^(9/20) < q*N*|x-a/q|。
-- child 2 en: The part of the open band where q*N*|x-a/q| realises B, that is N*|x-a/q| >= 1: prove 2*norm(S) <= N^eta*N/sqrt(q*N*|x-a/q|) for N^(9/20) < q*N*|x-a/q|.

theorem Conjectures.Cuts.Cutf310ebbb6724e99f44f7c858
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → (↑x5 : ℝ) * (↑x4 : ℝ) * |x9 - ↑x8 / ↑x5| ≤ (↑x5 : ℝ) → (↑x4 : ℝ) ^ (9 / 20 : ℝ) < (↑x5 : ℝ) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √↑x5)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → (↑x5 : ℝ) ≤ (↑x5 : ℝ) * (↑x4 : ℝ) * |x9 - ↑x8 / ↑x5| → (↑x4 : ℝ) ^ (9 / 20 : ℝ) < (↑x5 : ℝ) * (↑x4 : ℝ) * |x9 - ↑x8 / ↑x5| → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √((↑x5 : ℝ) * (↑x4 : ℝ) * |x9 - ↑x8 / ↑x5|)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (2 : ℕ) ≤ x4 → ∀ (x8 : ℤ) (x9 : ℝ), (0 : ℕ) < x5 → x5 ^ (2 : ℕ) ≤ x4 → x8.natAbs.Coprime x5 → |x9 - ↑x8 / ↑x5| ≤ (1 : ℝ) / (↑x5 * √↑x4) → ↑x4 ^ (5 / 12 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → ↑x4 ^ (9 / 20 : ℝ) < Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|) → (2 : ℝ) * ‖∑ x16 ∈ Finset.range x4 with Nat.Prime x16, ↑(ArithmeticFunction.vonMangoldt x16) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x16 * x9) * Complex.I)‖ ≤ ↑x4 ^ x1 * ↑x4 / √(Max.max (↑x5) (↑x5 * ↑x4 * |x9 - ↑x8 / ↑x5|))) := by
  intro η hη
  obtain ⟨N₁, hA⟩ := h₁ η hη
  obtain ⟨N₂, hB⟩ := h₂ η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro N q hN hN2 a x hq hq2 hcop hx hband1 hband2
  rcases le_total ((↑q : ℝ) * (↑N : ℝ) * |x - ↑a / ↑q|) (↑q : ℝ) with hle | hle
  · have hmax : Max.max (↑q : ℝ) ((↑q : ℝ) * (↑N : ℝ) * |x - ↑a / ↑q|) = (↑q : ℝ) :=
      max_eq_left hle
    have hband : (↑N : ℝ) ^ (9 / 20 : ℝ) < (↑q : ℝ) := by
      rw [hmax] at hband2
      exact hband2
    have hres := hA N q (le_trans (le_max_left N₁ N₂) hN) hN2 a x hq hq2 hcop hx hle hband
    rw [hmax]
    exact hres
  · have hmax : Max.max (↑q : ℝ) ((↑q : ℝ) * (↑N : ℝ) * |x - ↑a / ↑q|) =
        (↑q : ℝ) * (↑N : ℝ) * |x - ↑a / ↑q| := max_eq_right hle
    have hband : (↑N : ℝ) ^ (9 / 20 : ℝ) < (↑q : ℝ) * (↑N : ℝ) * |x - ↑a / ↑q| := by
      rw [hmax] at hband2
      exact hband2
    have hres := hB N q (le_trans (le_max_right N₁ N₂) hN) hN2 a x hq hq2 hcop hx hle hband
    rw [hmax]
    exact hres
