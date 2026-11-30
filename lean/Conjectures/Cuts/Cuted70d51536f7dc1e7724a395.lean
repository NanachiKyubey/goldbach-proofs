import Mathlib

/-!
Cut of `L-goldbach-cut-e19459ba0d775995868d5178` by bisecting the short window.

child 1 zh: 短窗口下半段 [n-h, (n-h+n)/2] 上无哥德巴赫表示的偶数个数不超过 C * h^(1-delta)。
child 1 en: In the lower half of the short window the count of non-representable even numbers is at most C * h^(1-delta).

child 2 zh: 短窗口上半段 [(n-h+n)/2+1, n] 上无哥德巴赫表示的偶数个数不超过 C * h^(1-delta)。
child 2 en: In the upper half of the short window the count of non-representable even numbers is at most C * h^(1-delta).
-/

theorem Conjectures.Cuts.Cuted70d51536f7dc1e7724a395
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) ((x6 - x7 + x6) / (2 : ℕ)) | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc ((x6 - x7 + x6) / (2 : ℕ) + (1 : ℕ)) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ (1 / 2 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3) := by
  classical
  intro e he
  obtain ⟨d1, C1, hd1, hd1lt, hC1, N1, hN1⟩ := h₁ e he
  obtain ⟨d2, C2, hd2, hd2lt, hC2, N2, hN2⟩ := h₂ e he
  refine ⟨min d1 d2, C1 + C2, lt_min hd1 hd2, lt_of_le_of_lt (min_le_left _ _) hd1lt,
    by linarith, max (max N1 N2) 1, ?_⟩
  intro n k hnk hkn hlo hhi
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hnk
  have e1 := hN1 n k (le_trans (le_max_left N1 N2) (le_trans (le_max_left (max N1 N2) 1) hnk)) hkn hlo hhi
  have e2 := hN2 n k (le_trans (le_max_right N1 N2) (le_trans (le_max_left (max N1 N2) 1) hnk)) hkn hlo hhi
  have hu : Finset.Icc (n - k) ((n - k + n) / (2 : ℕ)) ∪
      Finset.Icc ((n - k + n) / (2 : ℕ) + (1 : ℕ)) n = Finset.Icc (n - k) n := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have key : ∀ (p : ℕ → Prop), ∀ _ : DecidablePred p,
      ((Finset.filter p (Finset.Icc (n - k) n)).card : ℝ)
        = ((Finset.filter p (Finset.Icc (n - k) ((n - k + n) / (2 : ℕ)))).card : ℝ)
          + ((Finset.filter p (Finset.Icc ((n - k + n) / (2 : ℕ) + (1 : ℕ)) n)).card : ℝ) := by
    intro p _
    have hd : Disjoint (Finset.filter p (Finset.Icc (n - k) ((n - k + n) / (2 : ℕ))))
        (Finset.filter p (Finset.Icc ((n - k + n) / (2 : ℕ) + (1 : ℕ)) n)) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx hx2
      omega
    rw [← hu, Finset.filter_union, Finset.card_union_of_disjoint hd]
    push_cast
    ring
  rw [key (fun x12 : ℕ => (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13)))]
  push_cast
  have hpos : (0 : ℝ) ≤ (7 / 120 : ℝ) + e := by linarith
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hbase : (1 : ℝ) ≤ (n : ℝ) ^ ((7 / 120 : ℝ) + e) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1r hpos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := le_trans hbase (le_of_lt hlo)
  have hp1 : (k : ℝ) ^ ((1 : ℝ) - d1) ≤ (k : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [min_le_left d1 d2])
  have hp2 : (k : ℝ) ^ ((1 : ℝ) - d2) ≤ (k : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [min_le_right d1 d2])
  have b1 : ((Finset.filter (fun x12 : ℕ => (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))) (Finset.Icc (n - k) ((n - k + n) / (2 : ℕ)))).card : ℝ)
      ≤ C1 * (k : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    le_trans e1 (mul_le_mul_of_nonneg_left hp1 (le_of_lt hC1))
  have b2 : ((Finset.filter (fun x12 : ℕ => (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))) (Finset.Icc ((n - k + n) / (2 : ℕ) + (1 : ℕ)) n)).card : ℝ)
      ≤ C2 * (k : ℝ) ^ ((1 : ℝ) - min d1 d2) :=
    le_trans e2 (mul_le_mul_of_nonneg_left hp2 (le_of_lt hC2))
  have hexp : (C1 + C2) * (k : ℝ) ^ ((1 : ℝ) - min d1 d2)
      = C1 * (k : ℝ) ^ ((1 : ℝ) - min d1 d2) + C2 * (k : ℝ) ^ ((1 : ℝ) - min d1 d2) := by
    ring
  linarith [b1, b2, hexp]
