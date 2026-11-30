import Mathlib

open scoped BigOperators

-- child 1 zh: 在某个带对数因子的辅助尺度上，每个充分大的偶数都有一致为正的互补素数质量。
-- child 1 en: At one logarithmically enlarged auxiliary scale, complementary primes have uniformly positive mass for every sufficiently large even integer.
-- child 2 zh: 对每个辅助尺度，在其九次方根乘对数因子以上的窗口内，双素数质量相对互补素数质量的正亏损满足均方界。
-- child 2 en: At each auxiliary scale, the squared deficit of prime-pair mass against a fixed positive fraction of complementary-prime mass has logarithmic savings in windows above the ninth-root threshold.

theorem Conjectures.Cuts.Cut8bf2813ccb3f3fe9a9eed127
    (hMass :
      let w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
      let Y (d : ℝ) (n : ℕ) := (n : ℝ) ^ ((21 : ℝ) / 40) * (Real.log (n : ℝ)) ^ d
      let slice (d : ℝ) (n : ℕ) := (Finset.range (n + 1)).filter
        (fun p : ℕ => Y d n < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y d n)
      let mass (d : ℝ) (n : ℕ) := (∑ p ∈ slice d n, w (n - p)) / Y d n
      ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∃ m : ℕ, ∀ n : ℕ, m ≤ n → Even n → c ≤ mass d n)
    (hTransfer :
      let w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
      let Y (d : ℝ) (n : ℕ) := (n : ℝ) ^ ((21 : ℝ) / 40) * (Real.log (n : ℝ)) ^ d
      let slice (d : ℝ) (n : ℕ) := (Finset.range (n + 1)).filter
        (fun p : ℕ => Y d n < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y d n)
      let mass (d : ℝ) (n : ℕ) := (∑ p ∈ slice d n, w (n - p)) / Y d n
      let pairs (d : ℝ) (n : ℕ) := (∑ p ∈ slice d n, w p * w (n - p)) / Y d n
      ∀ d A : ℝ, 0 < d → 0 < A → ∃ b κ K : ℝ, 0 < b ∧ 0 < κ ∧ 0 < K ∧
        ∃ x₀ : ℕ, ∀ X H : ℕ, x₀ ≤ X → H ≤ X →
          (Y d X) ^ ((1 : ℝ) / 9) * (Real.log (X : ℝ)) ^ b ≤ (H : ℝ) →
          (∑ n ∈ (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n),
            (max 0 (κ * mass d n - pairs d n)) ^ 2) ≤ K * (H : ℝ) / (Real.log (X : ℝ)) ^ A) :
    (∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ, X₀ ≤ X → H ≤ X → (X:ℝ)^((7:ℝ)/120) * (Real.log (X:ℝ))^B ≤ (H:ℝ) → ((((Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧ ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))).card):ℝ) ≤ C*(H:ℝ)/(Real.log (X:ℝ))^A) := by
  classical
  let w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
  let Y (d : ℝ) (n : ℕ) := (n : ℝ) ^ ((21 : ℝ) / 40) * (Real.log (n : ℝ)) ^ d
  let slice (d : ℝ) (n : ℕ) := (Finset.range (n + 1)).filter
    (fun p : ℕ => Y d n < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Y d n)
  let mass (d : ℝ) (n : ℕ) := (∑ p ∈ slice d n, w (n - p)) / Y d n
  let pairs (d : ℝ) (n : ℕ) := (∑ p ∈ slice d n, w p * w (n - p)) / Y d n
  obtain ⟨d, c, hd, hc, m, hm⟩ := hMass
  change ∀ n : ℕ, m ≤ n → Even n → c ≤ mass d n at hm
  intro A hA
  obtain ⟨b, κ, K, hb, hκ, hK, x₀, ht⟩ := hTransfer d A hd hA
  let B := max A (d / 9 + b)
  let v := (κ * c) ^ 2
  have hv : 0 < v := by dsimp [v]; positivity
  refine ⟨B, (m : ℝ) + K / v, lt_of_lt_of_le hA (le_max_left _ _), by positivity,
    max x₀ ⌈Real.exp 1⌉₊, ?_⟩
  intro X H hX hHX hsize
  have hExp : Real.exp 1 ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right x₀ ⌈Real.exp 1⌉₊).trans hX)
  have hx : 1 ≤ (X : ℝ) := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hExp
  have hLog : 1 ≤ Real.log (X : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp
  have hl : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one hLog
  have hxPower : 1 ≤ (X : ℝ) ^ ((7 : ℝ) / 120) := Real.one_le_rpow hx (by norm_num)
  have hScale : (Y d X) ^ ((1 : ℝ) / 9) * (Real.log (X : ℝ)) ^ b =
      (X : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (X : ℝ)) ^ (d / 9 + b) := by
    dsimp only [Y]
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hl.le _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ X), ← Real.rpow_mul hl.le,
      mul_assoc, ← Real.rpow_add hl]
    congr 1 <;> congr 1 <;> ring
  have hThreshold : (Y d X) ^ ((1 : ℝ) / 9) * (Real.log (X : ℝ)) ^ b ≤ (H : ℝ) := by
    rw [hScale]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLog
      (le_max_right A (d / 9 + b))) (by positivity)).trans hsize
  let T := (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n)
  let F := (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
    ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))
  let late := F.filter (fun n => m ≤ n)
  let cost (n : ℕ) := (max 0 (κ * mass d n - pairs d n)) ^ 2
  let Z := (H : ℝ) / (Real.log (X : ℝ)) ^ A
  have hZ : 1 ≤ Z := by
    apply (one_le_div (by positivity : 0 < (Real.log (X : ℝ)) ^ A)).2
    calc
      (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ B :=
        Real.rpow_le_rpow_of_exponent_le hLog (le_max_left _ _)
      _ ≤ (X : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (X : ℝ)) ^ B :=
        le_mul_of_one_le_left (by positivity) hxPower
      _ ≤ (H : ℝ) := hsize
  have hTotal : ∑ n ∈ T, cost n ≤ K * Z := by
    simpa only [T, cost, Z, mul_div_assoc] using
      ht X H ((le_max_left _ _).trans hX) hHX hThreshold
  have hSub : late ⊆ T := by
    intro n hn
    obtain ⟨hnF, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, h4, hEven, _⟩ := Finset.mem_filter.mp hnF
    exact Finset.mem_filter.mpr ⟨hnI, h4, hEven⟩
  have hPoint (n : ℕ) (hn : n ∈ late) : v ≤ cost n := by
    obtain ⟨hnF, hmn⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, _, hEven, hNoPair⟩ := Finset.mem_filter.mp hnF
    have hZero : (∑ p ∈ slice d n, w p * w (n - p)) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      by_cases hprime : Nat.Prime p
      · have hcomp : ¬ Nat.Prime (n - p) :=
          fun h => hNoPair p (Finset.mem_filter.mp hp).1 ⟨hprime, h⟩
        simp [w, hcomp]
      · simp [w, hprime]
    have hPair : pairs d n = 0 := by simp [pairs, hZero]
    have hLower : κ * c ≤ max 0 (κ * mass d n - pairs d n) := by
      rw [hPair, sub_zero]
      exact (mul_le_mul_of_nonneg_left (hm n hmn hEven) hκ.le).trans (le_max_right _ _)
    exact pow_le_pow_left₀ (mul_nonneg hκ.le hc.le) hLower 2
  have hWeighted : (late.card : ℝ) * v ≤ K * Z := calc
    _ = ∑ _n ∈ late, v := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ late, cost n := Finset.sum_le_sum hPoint
    _ ≤ ∑ n ∈ T, cost n := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun n _ _ => sq_nonneg _)
    _ ≤ K * Z := hTotal
  have hLate : (late.card : ℝ) ≤ K / v * Z := calc
    _ ≤ K * Z / v := (le_div_iff₀ hv).2 hWeighted
    _ = K / v * Z := by ring
  have hCover : F ⊆ Finset.range m ∪ late := by
    intro n hn
    by_cases h : n < m
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr h))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn, by omega⟩))
  have hCard : F.card ≤ m + late.card := by
    simpa only [Finset.card_range] using
      (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  calc
    (F.card : ℝ) ≤ (m : ℝ) + (late.card : ℝ) := by exact_mod_cast hCard
    _ ≤ (m : ℝ) * Z + K / v * Z := by
      linarith only [le_mul_of_one_le_right (Nat.cast_nonneg m) hZ, hLate]
    _ = ((m : ℝ) + K / v) * (H : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp [Z]; ring
