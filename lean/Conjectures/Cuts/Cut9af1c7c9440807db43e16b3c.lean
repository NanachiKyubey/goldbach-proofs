import Mathlib

/-!
# Cut of `L-goldbach-chen-opposite-shifts`

The frozen task bounds, with a power saving, the multiples of six that carry no
representation `n = p + q` with `p` a Chen prime (`p + 2` having at most two prime
factors, counted with multiplicity) and `q` a prime with `q - 2` having at most two
prime factors.

Every bad multiple of six fails for one of two disjoint reasons, and each reason is
isolated as a separate premise, phrased with `Set.ncard` so that the printed
statements do not depend on a decidability instance.

* `h1` (Goldbach exceptional set): the multiples of six in `[X, 2X]` that are not a
  sum of two primes at all have cardinality `O(X^(1 - delta))`.
* `h2` (reversed Chen sieve): the multiples of six in `[X, 2X]` that are a sum of two
  primes but carry no pair with both shifted summands almost prime have cardinality
  `O(X^(1 - delta))`.

The two inputs use different tools: the first is an exceptional-set theorem for the
binary Goldbach problem on a fixed residue class, the second is a two-dimensional
sieve estimate for the reversed shift `q - 2`.  The bridge is a union bound plus the
monotonicity of the map `X -> X^(1 - delta)`, and the final exponent is the minimum
of the two input exponents.
-/

-- child 1 zh: Goldbach 例外集输入：区间 [X,2X] 中不是两素数之和的 6 的倍数个数具有幂节省 O(X^(1-δ))。
-- child 1 en: Goldbach exceptional-set input: multiples of six in [X,2X] that are not a sum of two primes are O(X^(1-delta)).
-- child 2 zh: 反向陈筛输入：区间 [X,2X] 中是两素数之和但没有任何可行反向陈素数对的 6 的倍数个数具有幂节省 O(X^(1-δ))。
-- child 2 en: Reversed Chen sieve input: multiples of six in [X,2X] that are sums of two primes but carry no admissible reversed Chen pair are O(X^(1-delta)).

theorem Conjectures.Cuts.Cut9af1c7c9440807db43e16b3c
    (h₁ : ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} : ℝ) ≤ C * (X : ℝ) ^ (1 - δ))
    (h₂ : ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
        ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n} : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ)) :
    (by
      classical
      exact let ch := fun p : ℕ => Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        (((Finset.Icc X (2 * X)).filter (fun n : ℕ => n % 6 = 0 ∧
          ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5 ≤ q ∧
            (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) := by
  classical
  obtain ⟨δ₁, C₁, hδ₁pos, hδ₁lt, hC₁pos, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, C₂, hδ₂pos, hδ₂lt, hC₂pos, T₂, hT₂⟩ := h₂
  dsimp only
  refine ⟨min δ₁ δ₂ / 2, C₁ + C₂, ?_, ?_, ?_, max 1 (max T₁ T₂), ?_⟩
  · have h := lt_min hδ₁pos hδ₂pos
    linarith
  · have h := min_le_left δ₁ δ₂
    linarith
  · linarith
  · intro X hX
    have hX1 : 1 ≤ X := le_trans (le_max_left 1 (max T₁ T₂)) hX
    have hXa : T₁ ≤ X :=
      le_trans (le_trans (le_max_left T₁ T₂) (le_max_right 1 (max T₁ T₂))) hX
    have hXb : T₂ ≤ X :=
      le_trans (le_trans (le_max_right T₁ T₂) (le_max_right 1 (max T₁ T₂))) hX
    have hsub : {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)} ⊆
        ({n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} ∪
        {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
          ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n}) := by
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hn ⊢
      obtain ⟨hns, hn6, hbad⟩ := hn
      by_cases hp : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      · exact Or.inr ⟨hns, hn6, hp, hbad⟩
      · exact Or.inl ⟨hns, hn6, hp⟩
    have hfin : ({n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} ∪
        {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
          ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n}).Finite := by
      apply Set.Finite.union
      · exact Set.Finite.subset (Finset.finite_toSet _) (fun n hn => hn.1)
      · exact Set.Finite.subset (Finset.finite_toSet _) (fun n hn => hn.1)
    have hle : Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)} ≤
        Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} +
        Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
          ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n} := by
      calc Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)}
          ≤ Set.ncard ({n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} ∪
            {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
              (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
              ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
                Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n}) :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ _ := Set.ncard_union_le _ _
    have e0 : ((Finset.Icc X (2 * X)).filter (fun n : ℕ => n % 6 = 0 ∧
        ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n))).card =
        Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)} := by
      have hset : ({n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)} : Set ℕ) =
          ↑((Finset.Icc X (2 * X)).filter (fun n : ℕ => n % 6 = 0 ∧
            ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
              Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n))) := by
        ext n
        simp
      rw [hset, Set.ncard_coe_finset]
    have hp₁ : (X : ℝ) ^ (1 - δ₁) ≤ (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by
        have h := min_le_left δ₁ δ₂
        linarith)
    have hp₂ : (X : ℝ) ^ (1 - δ₂) ≤ (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1) (by
        have h := min_le_right δ₁ δ₂
        linarith)
    have b₁ := hT₁ X hXa
    have b₂ := hT₂ X hXb
    have c₁ : (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} : ℝ) ≤
        C₁ * (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) :=
      le_trans b₁ (mul_le_mul_of_nonneg_left hp₁ (le_of_lt hC₁pos))
    have c₂ : (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
        ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n} : ℝ) ≤
        C₂ * (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) :=
      le_trans b₂ (mul_le_mul_of_nonneg_left hp₂ (le_of_lt hC₂pos))
    calc (((Finset.Icc X (2 * X)).filter (fun n : ℕ => n % 6 = 0 ∧
        ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n))).card : ℝ)
        = (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
          ¬ (∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
            Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n)} : ℝ) := by
          rw [e0]
      _ ≤ (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n} : ℝ) +
          (Set.ncard {n : ℕ | n ∈ Finset.Icc X (2 * X) ∧ n % 6 = 0 ∧
            (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
            ¬ ∃ p q : ℕ, (Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
              Nat.Prime q ∧ 5 ≤ q ∧ (q - 2).primeFactorsList.length ≤ 2 ∧ p + q = n} : ℝ) := by
          exact_mod_cast hle
      _ ≤ C₁ * (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) + C₂ * (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) := by
          exact add_le_add c₁ c₂
      _ = (C₁ + C₂) * (X : ℝ) ^ (1 - (min δ₁ δ₂ / 2)) := by ring
