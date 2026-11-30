import Mathlib

/- 父题对每个 x3 要求 rad(1) * rad(x3) * rad(1 + x3) 的平方能压住 1 + x3，
   只需取常数 x1 = 1 并令 n = 1 + x3。把 n 的平方自由性一分为二：
   child 1 处理 n 平方自由的小情形（此时 rad n = n，一次幂即够）；
   child 2 处理 n 非平方自由的核心情形（需要平方）。
   child 1 zh: 平方自由整数 n 满足 n 不超过 rad(n - 1) 与 rad(n) 之积。
   child 1 en: A squarefree n is at most the product of rad(n - 1) and rad(n).
   child 2 zh: 非平方自由整数 n 满足 n 不超过 rad(n - 1) 与 rad(n) 之积的平方。
   child 2 en: A non-squarefree n is at most the square of the product of rad(n - 1) and rad(n). -/

theorem Conjectures.Cuts.Cutb8e8e5d59520535b6f3ed882
    (h₁ : ∀ (n : ℕ), Squarefree n → n ≤ (n - 1).primeFactors.prod id * n.primeFactors.prod id)
    (h₂ : ∀ (n : ℕ), ¬ Squarefree n → n ≤ ((n - 1).primeFactors.prod id * n.primeFactors.prod id) ^ (2 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), (1 : ℕ) < x3 → x2 ≤ (1 : ℕ) + x3 → (Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id < (1 : ℕ) + x3 → (1 : ℝ) + ↑x3 ≤ x1 * ↑((Nat.primeFactors (1 : ℕ)).prod id * x3.primeFactors.prod id * ((1 : ℕ) + x3).primeFactors.prod id) ^ (2 : ℕ)) := by
  refine ⟨1, by norm_num, 0, ?_⟩
  intro x3 hx3 hx2 hlt
  set n : ℕ := 1 + x3 with hn
  have hsub : n - 1 = x3 := by simp [n]
  have hcast : ((1 : ℝ) + ↑x3) = (n : ℝ) := by
    simp [n]
  have hprod : (Nat.primeFactors 1).prod id * x3.primeFactors.prod id * n.primeFactors.prod id
      = (n - 1).primeFactors.prod id * n.primeFactors.prod id := by
    simp [hsub]
  have hn1 : 1 ≤ n := by
    simp [n]
  have hnat : n ≤ ((n - 1).primeFactors.prod id * n.primeFactors.prod id) ^ (2 : ℕ) := by
    by_cases hs : Squarefree n
    · have hle := h₁ n hs
      have hb1 : 1 ≤ (n - 1).primeFactors.prod id * n.primeFactors.prod id := le_trans hn1 hle
      have hstep : n ≤ (n - 1).primeFactors.prod id * n.primeFactors.prod id * 1 := by
        simpa using hle
      have hstep2 : (n - 1).primeFactors.prod id * n.primeFactors.prod id * 1
          ≤ (n - 1).primeFactors.prod id * n.primeFactors.prod id
            * ((n - 1).primeFactors.prod id * n.primeFactors.prod id) :=
        Nat.mul_le_mul_left _ hb1
      have hfin : n ≤ ((n - 1).primeFactors.prod id * n.primeFactors.prod id)
          * ((n - 1).primeFactors.prod id * n.primeFactors.prod id) := le_trans hstep hstep2
      simpa [pow_two] using hfin
    · exact h₂ n hs
  rw [hcast, hprod]
  have hR : (n : ℝ) ≤ (((n - 1).primeFactors.prod id * n.primeFactors.prod id : ℕ) : ℝ) ^ (2 : ℕ) := by
    have := Nat.cast_le (α := ℝ).mpr hnat
    simpa using this
  nlinarith [hR]
