import Mathlib

-- child 1 zh: 构造一个平方根规模的稀疏素数集，覆盖每个候选素数数目至少为目标的四分之三次幂的正偶数。
-- child 1 en: Construct a square-root size set of primes hitting every positive even target with at least its three-fourths power of candidate primes.
-- child 2 zh: 对短区间内候选素数数目低于该门槛的偶数，证明任意对数幂节省。
-- child 2 en: Prove arbitrary log-power savings in short windows for even targets with candidate counts below the threshold.

theorem Conjectures.Cuts.Cutead9ac416b3e470dedc77e30
    (hHit : by
      classical
      let pairs := fun n : ℕ =>
        (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n - p)
      exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
          ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤
            C * Real.sqrt (X : ℝ)) ∧
        ∀ n : ℕ, 2 ≤ n → Even n → n ^ 3 ≤ (pairs n).card ^ 4 →
          ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n)
    (hFew : by
      classical
      let pairs := fun n : ℕ =>
        (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n - p)
      exact ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 : ℝ) / 120 + ε) ≤ (H : ℝ) →
          (({n : ℕ | Even n ∧ (n < 2 ∨ (pairs n).card ^ 4 < n ^ 3)} ∩
              (Finset.Icc (X - H) X : Set ℕ)).ncard : ℝ) ≤
            C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A)
    : (by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card:ℝ)≤C*Real.sqrt (X:ℝ)) ∧ ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  rcases hHit with ⟨B, hPrime, hSparse, hCovers⟩
  refine ⟨B, hPrime, ?_, ?_⟩
  · obtain ⟨D, hD, hSize⟩ := hSparse
    refine ⟨D, hD, fun X hX => ?_⟩
    have hCard :
        ((Finset.Icc 1 X).filter (fun n => n ∈ B)).card =
          (B ∩ (Finset.Icc 1 X : Set ℕ)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    rw [hCard]
    exact hSize X hX
  · intro ε hε A
    obtain ⟨C, hC, T, hBound⟩ := hFew ε hε A
    refine ⟨C, hC, T, ?_⟩
    intro X H hTX hHX hLength
    let pairs := fun n : ℕ =>
      (Finset.Icc 2 n).filter fun p => Nat.Prime p ∧ Nat.Prime (n - p)
    have hSubset :
        (Finset.Icc (X - H) X).filter
            (fun n => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p + q = n) ⊆
          (Finset.Icc (X - H) X).filter
            (fun n => Even n ∧ (n < 2 ∨ (pairs n).card ^ 4 < n ^ 3)) := by
      intro n hn
      obtain ⟨hIn, hEven, hMiss⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hIn, hEven, ?_⟩
      by_cases hnTwo : 2 ≤ n
      · exact Or.inr (lt_of_not_ge (fun hMany => hMiss (hCovers n hnTwo hEven hMany)))
      · exact Or.inl (Nat.lt_of_not_ge hnTwo)
    have hCard := Finset.card_le_card hSubset
    have hLowCard :
        ((Finset.Icc (X - H) X).filter
          (fun n => Even n ∧ (n < 2 ∨ (pairs n).card ^ 4 < n ^ 3))).card =
            ({n : ℕ | Even n ∧ (n < 2 ∨ (pairs n).card ^ 4 < n ^ 3)} ∩
              (Finset.Icc (X - H) X : Set ℕ)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    rw [hLowCard] at hCard
    exact (Nat.cast_le.mpr hCard).trans (hBound X H hTX hHX hLength)
