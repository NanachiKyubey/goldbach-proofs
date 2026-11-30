import Mathlib

theorem Conjectures.Cuts.Cut1363ae5c7008efe6c6bdbeb3
    (h₁ : ∀ (q a N : ℕ), 3 ≤ q → q ≤ 105 → 30 < q → a < q → Nat.Coprime a q →
      8000000000 ≤ N →
        (∑ n ∈ Finset.range (N / 2 + 1) with n % q = a % q,
          ArithmeticFunction.vonMangoldt n) - (N : ℝ) / (2 * (q.totient : ℝ)) ≤
            (N : ℝ) / ((1680 : ℝ) * Real.log (N : ℝ)))
    (h₂ : ∀ (q a N : ℕ), 3 ≤ q → q ≤ 105 → 30 < q → a < q → Nat.Coprime a q →
      8000000000 ≤ N →
        (∑ n ∈ Finset.Ico (N / 2 + 1) (N + 1) with n % q = a % q,
          ArithmeticFunction.vonMangoldt n) - (N : ℝ) / (2 * (q.totient : ℝ)) ≤
            (N : ℝ) / ((1680 : ℝ) * Real.log (N : ℝ))) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (30 : ℕ) < x1 → x2 < x1 → x2.Coprime x1 → (8000000000 : ℕ) ≤ x3 → ∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient ≤ ↑x3 / ((840 : ℝ) * Real.log ↑x3)) := by
  intro q a N hq hq105 hq30 ha haq hN
  have step1 :
      (∑ n ∈ Finset.range (N + 1) with n % q = a % q, ArithmeticFunction.vonMangoldt n)
        = (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % q = a % q ∧ n ≤ N / 2),
            ArithmeticFunction.vonMangoldt n)
          + (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % q = a % q ∧ ¬ n ≤ N / 2),
            ArithmeticFunction.vonMangoldt n) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.range (N + 1)).filter fun n => n % q = a % q) (fun n => n ≤ N / 2)]
    simp only [Finset.filter_filter]
  have e1 : (Finset.range (N + 1)).filter (fun n => n % q = a % q ∧ n ≤ N / 2)
      = (Finset.range (N / 2 + 1)).filter (fun n => n % q = a % q) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_trans h1 (Nat.div_le_self N 2), h2, h1⟩
  have e2 : (Finset.range (N + 1)).filter (fun n => n % q = a % q ∧ ¬ n ≤ N / 2)
      = (Finset.Ico (N / 2 + 1) (N + 1)).filter (fun n => n % q = a % q) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [step1, e1, e2]
  have hA := h₁ q a N hq hq105 hq30 ha haq hN
  have hB := h₂ q a N hq hq105 hq30 ha haq hN
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    have hq0 : 0 < q := by omega
    have h := Nat.totient_pos.mpr hq0
    exact_mod_cast h
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by
    apply Real.log_pos
    have h1 : 1 < N := by omega
    exact_mod_cast h1
  have htot : (N : ℝ) / (2 * (q.totient : ℝ)) + (N : ℝ) / (2 * (q.totient : ℝ))
      = (N : ℝ) / (q.totient : ℝ) := by
    have hne : (q.totient : ℝ) ≠ 0 := ne_of_gt hφpos
    field_simp
    ring
  have hlog : (N : ℝ) / ((1680 : ℝ) * Real.log (N : ℝ))
      + (N : ℝ) / ((1680 : ℝ) * Real.log (N : ℝ))
      = (N : ℝ) / ((840 : ℝ) * Real.log (N : ℝ)) := by
    have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hLpos
    field_simp
    ring
  linarith