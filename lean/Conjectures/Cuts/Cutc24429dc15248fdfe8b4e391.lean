import Mathlib

-- child 1 en: Outside a log-power exceptional set find balanced ordered prime pairs for which, after removing the least prime factor of the shifted gap, the cofactor is one or has no prime divisor at or below its cube root.
-- child 1 zh: 除去具有任意对数幂节省的例外，找到有序平衡素数对，使差加一剥去最小素因子后，余因子等于一或没有不超过其立方根的素因子。
-- child 2 en: For every integer at least two, peeling its least prime factor leaves at most two factors with multiplicity if the cofactor is one or lies below the cube of its least prime divisor.
-- child 2 zh: 对每个至少为二的整数，剥去最小素因子后，若余因子为一或小于其最小素因子的立方，则原数的素因子总数计重至多为三。

theorem Conjectures.Cuts.Cutc24429dc15248fdfe8b4e391
    (h₁ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (((Finset.Ioc (X / 2) X).filter (fun n : ℕ => Even n ∧
            ((Finset.range (n + 1)).filter (fun q : ℕ =>
              Nat.Prime (n - q) ∧ Nat.Prime q ∧ q < n - q ∧
              (n - q - q) ^ 2 ≤ n ∧ (((n - q - q + 1) / Nat.minFac (n - q - q + 1)) = 1 ∨ ((n - q - q + 1) / Nat.minFac (n - q - q + 1)) < (Nat.minFac ((n - q - q + 1) / Nat.minFac (n - q - q + 1))) ^ 3))) = ∅)).card : ℝ) *
            (Real.log (X : ℝ)) ^ A ≤ (X : ℝ))
    (h₂ : ∀ g : ℕ, 2 ≤ g → ((g / Nat.minFac g) = 1 ∨ (g / Nat.minFac g) < (Nat.minFac (g / Nat.minFac g)) ^ 3) → g.primeFactorsList.length ≤ 3) : (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  classical
  dsimp only
  intro A
  obtain ⟨X₀, hX₀⟩ := h₁ A
  refine ⟨max X₀ 2, ?_⟩
  intro X hX
  have hXpos : 1 ≤ X := by omega
  have hlog : 0 ≤ (Real.log (X : ℝ)) ^ A :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast hXpos)) A
  refine le_trans ?_ (hX₀ X (by omega))
  apply mul_le_mul_of_nonneg_right _ hlog
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hr, he, hbad⟩ := (@Finset.mem_filter ℕ _ (Classical.decPred _) _ n).mp hn
  refine Finset.mem_filter.mpr ⟨hr, he, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro q hmem
  obtain ⟨hqRange, hp, hq, hlt, hdist, hsift⟩ := Finset.mem_filter.mp hmem
  have hqn : q ≤ n := by have := Finset.mem_range.mp hqRange; omega
  exact hbad ⟨n - q, q, hp, hq, Nat.sub_add_cancel hqn, hlt, hdist,
    h₂ (n - q - q + 1) (by omega) hsift⟩
