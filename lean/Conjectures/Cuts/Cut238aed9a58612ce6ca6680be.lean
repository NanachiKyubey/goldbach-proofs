import Mathlib

-- child 1 zh: 每个宽度至多一万的网格区间，用左端点的素数幂和验证右端点主项所需的下界。
-- child 1 en: On each grid cell of width at most ten thousand, certify the lower bound using the left endpoint sum and the right endpoint main term.
-- child 2 zh: 在同一网格上，用右端点的素数幂和验证左端点主项所需的上界。
-- child 2 en: On the same grid, certify the upper bound using the right endpoint sum and the left endpoint main term.

theorem Conjectures.Cuts.Cut238aed9a58612ce6ca6680be
    (hLower :
      let S := fun (q a t : ℕ) =>
        @Finset.sum ℕ ℝ _
          (@Finset.filter ℕ (fun j : ℕ => j % q = a % q) _ (Finset.range (t + 1)))
          (fun j : ℕ => ArithmeticFunction.vonMangoldt j)
      let R := fun t : ℕ => 4 * Real.sqrt (t : ℝ) + Real.log (t : ℝ)
      ∀ q a t : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
        10 ^ 10 ≤ t → t ≤ 10 ^ 12 → 10000 ∣ t →
        ((min (t + 10000) (10 ^ 12) : ℕ) : ℝ) / (q.totient : ℝ) - R t ≤ S q a t)
    (hUpper :
      let S := fun (q a t : ℕ) =>
        @Finset.sum ℕ ℝ _
          (@Finset.filter ℕ (fun j : ℕ => j % q = a % q) _ (Finset.range (t + 1)))
          (fun j : ℕ => ArithmeticFunction.vonMangoldt j)
      let R := fun t : ℕ => 4 * Real.sqrt (t : ℝ) + Real.log (t : ℝ)
      ∀ q a t : ℕ, 3 ≤ q → q ≤ 105 → a < q → a.Coprime q →
        10 ^ 10 ≤ t → t ≤ 10 ^ 12 → 10000 ∣ t →
        S q a (min (t + 10000) (10 ^ 12)) ≤ (t : ℝ) / (q.totient : ℝ) + R t) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) := by
  intro q a n hq hqMax ha hCoprime hnMin hnMax
  let S := fun (q a t : ℕ) =>
    ∑ j ∈ Finset.range (t + 1) with Nat.mod j q = Nat.mod a q,
      ArithmeticFunction.vonMangoldt j
  let R := fun t : ℕ => 4 * Real.sqrt (t : ℝ) + Real.log (t : ℝ)
  change |S q a n - (n : ℝ) / (q.totient : ℝ)| ≤ R n
  let t := n / 10000 * 10000
  let u := min (t + 10000) (10 ^ 12)
  have hnt : t ≤ n := by
    dsimp [t]
    omega
  have htn : n ≤ t + 10000 := by
    dsimp [t]
    omega
  have htMin : 10 ^ 10 ≤ t := by
    dsimp [t]
    norm_num at hnMin ⊢
    omega
  have htMax : t ≤ 10 ^ 12 := hnt.trans hnMax
  have hnu : n ≤ u := le_min htn hnMax
  have htGrid : 10000 ∣ t := ⟨n / 10000, by simp [t, Nat.mul_comm]⟩
  have hSum (x y : ℕ) (hxy : x ≤ y) : S q a x ≤ S q a y := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hxy))
    · intro j _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have htReal : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnt
  have huReal : (n : ℝ) ≤ (u : ℝ) := by exact_mod_cast hnu
  have htPos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast (show 0 < t from (by decide : 0 < 10 ^ 10).trans_le htMin)
  have hR : R t ≤ R n := by
    dsimp [R]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htReal) (by norm_num))
      (Real.log_le_log htPos htReal)
  have hDen : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have hlo := hLower q a t hq hqMax ha hCoprime htMin htMax htGrid
  have hhi := hUpper q a t hq hqMax ha hCoprime htMin htMax htGrid
  change (u : ℝ) / (q.totient : ℝ) - R t ≤ S q a t at hlo
  change S q a u ≤ (t : ℝ) / (q.totient : ℝ) + R t at hhi
  have hleft := (sub_le_sub (div_le_div_of_nonneg_right huReal hDen) hR).trans
    (hlo.trans (hSum t n hnt))
  have hright := (hSum n u hnu).trans
    (hhi.trans (add_le_add (div_le_div_of_nonneg_right htReal hDen) hR))
  exact abs_le.mpr ⟨by linarith only [hleft], by linarith only [hright]⟩
