import Mathlib

-- child 1 zh: 定长窗口内的解析估计。对足够大的 k 和所有 a ≤ k³，区间 [a,a+k] 内的哥德巴赫例外数一致地节省 k 的一个正幂。
-- child 1 en: Uniform fixed-length estimate for Goldbach exceptions on [a,a+k] for all sufficiently large k and all a at most k cubed.
-- child 2 zh: 任意自然数子集的覆盖引理。将 k³ 范围内长 k 的局部密度界转为终点不超过 H² 的长 H 区间上的幂节省。
-- child 2 en: A covering lemma for arbitrary subsets. Transfer power savings on length k intervals up to k cubed to length H intervals with endpoint at most H squared.

theorem Conjectures.Cuts.Cutf6bd0ed12ed1ed0857f3036e
    (h₁ : ∃ d C : ℝ, 0 < d ∧ d < 1 ∧ 0 < C ∧ ∃ K : ℕ, ∀ k a : ℕ,
      K ≤ k → a ≤ k ^ 3 →
      (((Finset.Icc a (a + k)).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ)
        ≤ C * (k : ℝ) ^ (1 - d))
    (h₂ : ∀ b : ℕ → Bool, ∀ d C : ℝ, 0 < d → d < 1 → 0 < C → ∀ K : ℕ,
      (∀ k a : ℕ, K ≤ k → a ≤ k ^ 3 →
        (((Finset.Icc a (a + k)).filter (fun n => b n = true)).card : ℝ)
          ≤ C * (k : ℝ) ^ (1 - d)) →
      ∃ N : ℕ, ∀ X H : ℕ, N ≤ H → H ≤ X → X ≤ H ^ 2 →
        (((Finset.Icc (X - H) X).filter (fun n => b n = true)).card : ℝ)
          ≤ (4 * C) * (H : ℝ) ^ (1 - d / 2)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro ε _
  obtain ⟨d, C, hd, hd1, hC, K, hfixed⟩ := h₁
  let b (n : ℕ) : Bool := decide (4 ≤ n ∧ Even n ∧
    ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))
  obtain ⟨N, hlong⟩ := h₂ b d C hd hd1 hC K (by simpa [b] using hfixed)
  refine ⟨d / 2, 4 * C, by linarith, by linarith, by positivity, N ^ 2, ?_⟩
  intro X H hNX hHX _ hs
  rw [← Real.sqrt_eq_rpow] at hs
  have hx : (X : ℝ) ≤ (H : ℝ) ^ 2 := by
    calc
      (X : ℝ) = (Real.sqrt X) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  have hXH : X ≤ H ^ 2 := by exact_mod_cast hx
  have hNH : N ≤ H := by
    by_contra! hn
    have := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    omega
  simpa [b] using hlong X H hNH hHX hXH
