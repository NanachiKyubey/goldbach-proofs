import Mathlib

/-!
# Cut of `L-goldbach-digital-unbalanced-prime`

The frozen task bounds, with an intrinsic power saving, the even integers supported
on a fixed digit alphabet that have no prime pair `n = p + q` with `p^2 <= n`.

Every bad supported even target fails for one of two disjoint reasons.

* `h1` (Goldbach exceptional set on the digit-supported set): supported even `n`
  with no prime pair at all.
* `h2` (size-constrained pair): supported even `n` that are sums of two primes but
  where no pair has its smaller summand at most the square root of `n`.

The two inputs use different tools: the first is an exceptional-set theorem for a
sparse (digit restricted) target set, the second is a mixed long/short prime sum
estimate against the digital Fourier product.  The bridge is a union bound over the
two causes together with `1 + |S| >= 1` for the exponent comparison; the exponent
is the minimum of the two input exponents.
-/

-- child 1 zh: 数字支撑集上的 Goldbach 例外集：没有素数对的支撑偶数具有幂节省 O((1+|S|)^(1-δ))。
-- child 1 en: Goldbach exceptional set on digit-supported targets: supported even n without any prime pair are O((1+|S|)^(1-delta)).
-- child 2 zh: 尺寸约束对：是两素数之和但没有小加数不超过平方根的素对的支撑偶数具有同一幂节省。
-- child 2 en: Size-constrained pairs: supported even n that are sums of two primes but have no pair with the smaller summand at most the square root are O((1+|S|)^(1-delta)).

theorem Conjectures.Cuts.Cut877dedd5418619def9a4807d
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        (Set.ncard {n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : ℝ) ≤ C * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - δ))
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        (Set.ncard {n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : ℝ) ≤ C * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - δ)) :
    (by
      classical
      exact ∀ b : ℕ, 2≤b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2≤D.card → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D); (((S).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ p^2≤n)).card:ℝ) ≤ C*(1+(S.card:ℝ))^(1-δ)) := by
  classical
  intro b hb D hD hDcard
  obtain ⟨δ₁, C₁, hδ₁pos, hδ₁lt, hC₁pos, hT₁⟩ := h₁ b hb D hD hDcard
  obtain ⟨δ₂, C₂, hδ₂pos, hδ₂lt, hC₂pos, hT₂⟩ := h₂ b hb D hD hDcard
  refine ⟨min δ₁ δ₂ / 2, C₁ + C₂, ?_, ?_, ?_, ?_⟩
  · have h := lt_min hδ₁pos hδ₂pos
    linarith
  · have h := min_le_left δ₁ δ₂
    linarith
  · linarith
  · intro k
    dsimp only
    have hsub : ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) ⊆ ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ) ∪ ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) := by
      intro n hn
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_filter] at hn ⊢
      obtain ⟨hnS, hneven, hbad⟩ := hn
      by_cases hp : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      · exact Or.inr ⟨hnS, hneven, hp, hbad⟩
      · exact Or.inl ⟨hnS, hneven, hp⟩
    have hfin : ((({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ)) ∪ (({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ))).Finite := by
      have h₁fin : ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ).Finite := by
        apply Set.Finite.subset (Finset.finite_toSet (Finset.range (b ^ k)))
        intro n hn
        simp only [Set.mem_ofPred_eq, Finset.mem_filter] at hn
        exact hn.1.1
      have h₂fin : ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ).Finite := by
        apply Set.Finite.subset (Finset.finite_toSet (Finset.range (b ^ k)))
        intro n hn
        simp only [Set.mem_ofPred_eq, Finset.mem_filter] at hn
        exact hn.1.1
      exact h₁fin.union h₂fin
    have hle : Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) ≤ Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ) + Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) := by
      calc Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ)
          ≤ Set.ncard (({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ) ∪ ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ)) := Set.ncard_le_ncard hsub hfin
        _ ≤ _ := Set.ncard_union_le _ _
    have e0 : (((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n))).card) = Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) := by
      have hset : ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) = ↑((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n))) := by
        ext n
        simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_coe]
      rw [hset, Set.ncard_coe_finset]
    have hbase : (1 : ℝ) ≤ (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) := by
      have : (0 : ℝ) ≤ ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ) := Nat.cast_nonneg _
      linarith
    have hp₁ : (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - δ₁) ≤ (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by
        have h := min_le_left δ₁ δ₂
        linarith)
    have hp₂ : (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - δ₂) ≤ (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by
        have h := min_le_right δ₁ δ₂
        linarith)
    have c₁ : (Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ) : ℝ) ≤ C₁ * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) :=
      le_trans (hT₁ k) (mul_le_mul_of_nonneg_left hp₁ (le_of_lt hC₁pos))
    have c₂ : (Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) : ℝ) ≤ C₂ * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) :=
      le_trans (hT₂ k) (mul_le_mul_of_nonneg_left hp₂ (le_of_lt hC₂pos))
    calc ((((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n))).card : ℝ))
        = (Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) : ℝ) := by rw [e0]
      _ ≤ (Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)} : Set ℕ) : ℝ) + (Set.ncard ({n : ℕ | n ∈ ((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D)) ∧ Even n ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ p ^ 2 ≤ n)} : Set ℕ) : ℝ) := by
          exact_mod_cast hle
      _ ≤ C₁ * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) + C₂ * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) := by
          exact add_le_add c₁ c₂
      _ = (C₁ + C₂) * (1 + ((((Finset.range (b ^ k)).filter (fun n : ℕ => ∀ i < k, (n / b ^ i) % b ∈ D))).card : ℝ)) ^ (1 - (min δ₁ δ₂ / 2)) := by ring
