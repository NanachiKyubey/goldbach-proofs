import Mathlib

/-!
Cut of L-goldbach-cut-a74a5f42dcb470a86f9d4c61 (balanced two-Chen defect on
the starting segment: for some delta in (0, 1) and all large X, the m in
[4, X/2] congruent to 4 modulo 6 with no representation m = p + q by primes
p, q with p + 2 and q + 2 having at most two prime factors and (p - q)^2 <= m
number at most X^(1 - delta) / 2).

Blocker addressed: the parent asks for four simultaneous conditions on one
pair (two primalities, two almost-primalities) inside a window of length
sqrt(m) around m/2. The primality pair is a short-interval binary Goldbach
problem, attacked by the circle method and exceptional-set estimates; the
almost-prime conditions on the shifts are a sieve problem. A defect of the
parent can come from either source, and the parent does not say which.

Split by first failure. Call m balanced-Goldbach if m = p + q with p, q prime
and (p - q)^2 <= m, with no condition on the shifts.

* child 1 (short-interval Goldbach only, no sieve condition): the m in
  [4, X/2], congruent to 4 modulo 6, that are not balanced-Goldbach number at
  most X^(1 - delta_1) / 4 for all large X.
* child 2 (Chen upgrade only): the m in the same range that are
  balanced-Goldbach but have no balanced representation with both shifts
  having at most two prime factors number at most X^(1 - delta_2) / 4 for all
  large X.

Both defect sets are subsets of the defect set of the parent, so neither
premise asks for more than the parent does (after shrinking delta and
enlarging the threshold), and neither implies it alone.

Combination proved here: the defect set of the parent is contained in the
union of the two sets (case split on balanced-Goldbach), so its size is at
most the sum; with delta the smaller of delta_1 and delta_2 and X >= 1,
X^(1 - delta_i) <= X^(1 - delta), which gives X^(1 - delta) / 2.

Child 1 is a self-contained statement in the literature form (exceptional set
for Goldbach with almost equal summands, here at the square-root scale) and
can be studied without any reference to Chen primes.
-/

-- child 1 zh: 仅短区间哥德巴赫：[4, X/2] 中模 6 余 4 且不能写成两个素数 p、q 之和并满足 (p−q)² ≤ m 的 m，个数至多为 X^(1−δ₁)/4（对充分大的 X）。
-- child 1 en: Short-interval Goldbach only: the m in [4, X/2] congruent to 4 modulo 6 that are not a sum of two primes p, q with (p - q)^2 <= m number at most X^(1 - delta_1)/4 for all large X.
-- child 2 zh: 仅陈素数升级：同一范围内能写成上述平衡素数对之和、但没有任何平衡表示使 p+2 与 q+2 都至多两个素因子的 m，个数至多为 X^(1−δ₂)/4（对充分大的 X）。
-- child 2 en: Chen upgrade only: the m in the same range that have a balanced prime pair but no balanced pair with both p + 2 and q + 2 having at most two prime factors number at most X^(1 - delta_2)/4 for all large X.

theorem Conjectures.Cuts.Cute4daf6cd04ceee1a770034d2
    (h₁ : (∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (N₀ : ℕ), ∀ (X : ℕ), N₀ ≤ X →
      (↑{m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
        ≤ (1 / 4 : ℝ) * (↑X : ℝ) ^ ((1 : ℝ) - δ)))
    (h₂ : (∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ < (1 : ℝ) ∧ ∃ (N₀ : ℕ), ∀ (X : ℕ), N₀ ≤ X →
      (↑{m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ (∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
        ≤ (1 / 4 : ℝ) * (↑X : ℝ) ^ ((1 : ℝ) - δ))) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Icc (4 : ℕ) (x3 / (2 : ℕ)) | x5 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ (x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x5 - x6 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x5 - x6 - x6) ^ (2 : ℕ) ≤ x5}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1)) := by
  obtain ⟨d1, hd1, hd1', N1, hN1⟩ := h₁
  obtain ⟨d2, hd2, hd2', N2, hN2⟩ := h₂
  refine ⟨min d1 d2, lt_min hd1 hd2, (min_le_left d1 d2).trans_lt hd1', max (max N1 N2) 1, ?_⟩
  intro X hX
  have hX1 : N1 ≤ X := (le_max_left N1 N2).trans ((le_max_left _ _).trans hX)
  have hX2 : N2 ≤ X := (le_max_right N1 N2).trans ((le_max_left _ _).trans hX)
  have hX0 : (1 : ℝ) ≤ (↑X : ℝ) := by exact_mod_cast (le_max_right (max N1 N2) 1).trans hX
  have q1 := hN1 X hX1
  have q2 := hN2 X hX2
  have e1 : (↑X : ℝ) ^ ((1 : ℝ) - d1) ≤ (↑X : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    Real.rpow_le_rpow_of_exponent_le hX0 (by linarith [min_le_left d1 d2])
  have e2 : (↑X : ℝ) ^ ((1 : ℝ) - d2) ≤ (↑X : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    Real.rpow_le_rpow_of_exponent_le hX0 (by linarith [min_le_right d1 d2])
  have hsub : {m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}
      ⊆ {m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}
        ∪ {m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ (∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)} := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, hm6, hbad⟩ := hm
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hA : (∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)
    · exact Or.inr ⟨hmI, hm6, hA, hbad⟩
    · exact Or.inl ⟨hmI, hm6, hA⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : ({m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
      ≤ ({m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ)
        + ({m ∈ Finset.Icc (4 : ℕ) (X / (2 : ℕ)) | m % (6 : ℕ) = (4 : ℕ) ∧ (∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m) ∧ ¬(∃ p ∈ Finset.range (m + (1 : ℕ)), Nat.Prime p ∧ Nat.Prime (m - p) ∧ (p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (m - p + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ) ∧ (p - (m - p)) ^ (2 : ℕ) ≤ m ∧ (m - p - p) ^ (2 : ℕ) ≤ m)}.card : ℝ) := by
    exact_mod_cast hcard
  linarith
