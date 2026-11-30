import Mathlib

-- child 1 zh: 对最高位 d 满足 b ≤ 2d 的完整数字区间，证明例外数相对于这些区间内的合法数字个数有幂节省。
-- child 1 en: Bound Goldbach exceptions with a power saving relative to the allowed words in the complete leading-digit intervals, where the leading digit d satisfies b ≤ 2d.
-- child 2 zh: 对奇数底 b 的边界最高位 d = ⌊b/2⌋，在中点截断后的合法数字中证明相对幂节省。
-- child 2 en: For odd bases, bound exceptions with a power saving relative to the permitted words in the leading-digit interval d = floor(b/2) after clipping at the midpoint.

theorem Conjectures.Cuts.Cutf7196f03d0050f3d7036d368
    (hComplete : ∀ (b : ℕ), 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        let S := (Finset.Ico (b ^ (k + 1) / 2) (b ^ (k + 1))).filter (fun n =>
          (∀ i < k + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < k + 1, i + 1 < k + 1 → n / b ^ i % b ≠ n / b ^ (i + 1) % b)
        let T := S.filter (fun n => b ≤ 2 * (n / b ^ k))
        (((T.filter (fun n => Even n ∧ ¬ ∃ p ∈ Finset.range (n + 1),
          Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)) ≤ C * (1 + (T.card : ℝ)) ^ (1 - δ))
    (hBoundary : ∀ (b : ℕ), 2 ≤ b → ∀ D ⊆ Finset.range b, 3 ≤ D.card →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ,
        let S := (Finset.Ico (b ^ (k + 1) / 2) (b ^ (k + 1))).filter (fun n =>
          (∀ i < k + 1, n / b ^ i % b ∈ D) ∧
          ∀ i < k + 1, i + 1 < k + 1 → n / b ^ i % b ≠ n / b ^ (i + 1) % b)
        let T := S.filter (fun n => b % 2 = 1 ∧ n / b ^ k = b / 2)
        (((T.filter (fun n => Even n ∧ ¬ ∃ p ∈ Finset.range (n + 1),
          Nat.Prime p ∧ Nat.Prime (n - p))).card : ℝ)) ≤ C * (1 + (T.card : ℝ)) ^ (1 - δ)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (3 : ℕ) ≤ x3.card → (∃ x7 ∈ x3, x1 / (2 : ℕ) ≤ x7) → ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∀ (x10 : ℕ), ↑{x11 ∈ {x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1} | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card ≤ x9 * ((1 : ℝ) + ↑{x11 ∈ Finset.Ico (x1 ^ x10 / (2 : ℕ)) (x1 ^ x10) | (∀ x12 < x10, x11 / x1 ^ x12 % x1 ∈ x3) ∧ ∀ x12 < x10, x12 + (1 : ℕ) < x10 → x11 / x1 ^ x12 % x1 ≠ x11 / x1 ^ (x12 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x8)) := by
  have upperHalfLeadingDigit {b k n : ℕ} (hb : 2 ≤ b)
      (hn : b ^ (k + 1) / 2 ≤ n) :
      b ≤ 2 * (n / b ^ k) ∨ (b % 2 = 1 ∧ n / b ^ k = b / 2) := by
    have hm : 0 < b ^ k := pow_pos (by omega) _
    have ht : b / 2 * b ^ k ≤ b ^ (k + 1) / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [pow_succ, mul_right_comm]
      calc b / 2 * 2 * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self b 2)
        _ = b ^ k * b := Nat.mul_comm _ _
    have hd : b / 2 ≤ n / b ^ k := (Nat.le_div_iff_mul_le hm).2 (ht.trans hn)
    omega
  intro b hb D hD _ hDsize _
  obtain ⟨δ₁, C₁, hδ₁, hδ₁lt, hC₁, h₁⟩ := hComplete b hb D hD hDsize
  obtain ⟨δ₂, C₂, hδ₂, _, hC₂, h₂⟩ := hBoundary b hb D hD hDsize
  let δ := min δ₁ δ₂
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁lt
  let words (k : ℕ) := (Finset.Ico (b ^ k / 2) (b ^ k)).filter (fun n =>
    (∀ i < k, n / b ^ i % b ∈ D) ∧
    ∀ i < k, i + 1 < k → n / b ^ i % b ≠ n / b ^ (i + 1) % b)
  let bad (n : ℕ) := Even n ∧ ¬ ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)
  refine ⟨δ, C₁ + C₂ + 1, lt_min hδ₁ hδ₂, hδlt, by positivity, ?_⟩
  intro k
  change (((words k).filter bad).card : ℝ) ≤ (C₁ + C₂ + 1) * (1 + ((words k).card : ℝ)) ^ (1 - δ)
  have base (A : Finset ℕ) : (1 : ℝ) ≤ 1 + (A.card : ℝ) :=
    le_add_of_nonneg_right (Nat.cast_nonneg _)
  have exponent : 0 ≤ 1 - δ := sub_nonneg.mpr hδlt.le
  cases k with
  | zero =>
    have hsub : (words 0).filter bad ⊆ ({0} : Finset ℕ) := by
      intro n hn
      have hn' := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
      have hzero : n = 0 := by simpa [pow_zero, Nat.lt_one_iff] using hn'
      simp [hzero]
    have hc : (((words 0).filter bad).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact hc.trans (by
      have hr := Real.one_le_rpow (base (words 0)) exponent
      nlinarith)
  | succ k =>
    let S := words (k + 1)
    let A := S.filter (fun n => b ≤ 2 * (n / b ^ k))
    let B := S.filter (fun n => b % 2 = 1 ∧ n / b ^ k = b / 2)
    have hcover : S.filter bad ⊆ A.filter bad ∪ B.filter bad := by
      intro n hn
      obtain ⟨hS, hbad⟩ := Finset.mem_filter.mp hn
      have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hS).1).1
      rcases upperHalfLeadingDigit hb hl with ha | hboundary
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS, ha⟩, hbad⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS, hboundary⟩, hbad⟩)
    have hcount : ((S.filter bad).card : ℝ) ≤ ((A.filter bad).card : ℝ) + ((B.filter bad).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have compare {T : Finset ℕ} (hTS : T ⊆ S) {d : ℝ} (hd : δ ≤ d) :
        (1 + (T.card : ℝ)) ^ (1 - d) ≤ (1 + (S.card : ℝ)) ^ (1 - δ) := by
      have hcard : (T.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hTS
      exact (Real.rpow_le_rpow_of_exponent_le (base T) (sub_le_sub_left hd 1)).trans
        (Real.rpow_le_rpow (by positivity) (add_le_add_right hcard 1) exponent)
    have hA : ((A.filter bad).card : ℝ) ≤ C₁ * (1 + (S.card : ℝ)) ^ (1 - δ) :=
      (h₁ k).trans (mul_le_mul_of_nonneg_left (compare (Finset.filter_subset _ _) (min_le_left _ _)) hC₁.le)
    have hB : ((B.filter bad).card : ℝ) ≤ C₂ * (1 + (S.card : ℝ)) ^ (1 - δ) :=
      (h₂ k).trans (mul_le_mul_of_nonneg_left (compare (Finset.filter_subset _ _) (min_le_right _ _)) hC₂.le)
    change ((S.filter bad).card : ℝ) ≤ _
    have hr := Real.one_le_rpow (base S) exponent
    nlinarith
