import Mathlib

/-!
Bridge for L-goldbach-cut-c2aabd276da2171adc65041a.

The frozen statement asks for one of the three adjacent even targets n-2, n, n+2 to be a sum of
two primes with the first prime in the central window 3p <= 2n <= 6p.

This bridge separates the weighted three-target convolution into its two-target part (the
targets n-2 and n) and the single remaining target n+2, asks for a one-sided lower bound on
the first part and a positive lower bound on the second, and then extracts an honest prime
pair from the positivity of the total weight.
-/

-- child 1 zh: 两目标加权卷积的单侧下界：对充分大的偶 n（6 的倍数），前两个目标 n−2、n 上的加权卷积不小于 −1。
-- child 1 en: One-sided lower bound for the two-target weighted convolution on n-2 and n.

-- child 2 zh: 第三个目标 n+2 上的加权卷积有正下界：对充分大的偶 n（6 的倍数），该卷积不小于 2。
-- child 2 en: A positive lower bound of 2 for the weighted convolution on the single target n+2.

theorem Conjectures.Cuts.Cutdcf5f007202d5478bff28609
    (h₁ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n % (6 : ℕ) = (0 : ℕ) → -(1 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∑ j ∈ Finset.range 2, (((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p) * ((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p))))
    (h₂ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → n % (6 : ℕ) = (0 : ℕ) → (2 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), (((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p) * ((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * 2 - 2 - p)))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun n hn he h6 => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
  have hb1 := hN₁ n hn1 he h6
  have hb2 := hN₂ n hn2 he h6
  have hthnn : ∀ k : ℕ, (0 : ℝ) ≤ (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) k := by
    intro k
    by_cases hk : Nat.Prime k
    · simp only [hk, if_true]
      exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le hk))
    · simp only [hk, if_false]
      exact le_refl 0
  have hnonneg : ∀ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∀ j ∈ Finset.range 2, (0 : ℝ) ≤ (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) :=
    fun p hp j hj => mul_nonneg (hthnn p) (hthnn _)
  have hnonneg3 : ∀ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∀ j ∈ Finset.range 3, (0 : ℝ) ≤ (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) :=
    fun p hp j hj => mul_nonneg (hthnn p) (hthnn _)
  have hsplit : (∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∑ j ∈ Finset.range 3, (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p))
      = ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∑ j ∈ Finset.range 2, (((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p) * ((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p))) + ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), (((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p) * ((fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * 2 - 2 - p))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_range_succ (f := fun j => (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p)) 2]
  have htot : 0 < ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), ∑ j ∈ Finset.range 3, (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) := by
    rw [hsplit]
    linarith
  obtain ⟨p, hpI, hpin⟩ : ∃ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p), 0 < ∑ j ∈ Finset.range 3, (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) := by
    by_contra hcon
    push_neg at hcon
    have := Finset.sum_nonpos hcon
    linarith
  obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ Finset.range 3, 0 < (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) := by
    by_contra hcon
    push_neg at hcon
    have := Finset.sum_nonpos hcon
    linarith
  have hqpos : 0 < (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) := by
    by_contra hcon
    push_neg at hcon
    have : (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hthnn p) hcon
    linarith
  have hppos : 0 < (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p := by
    by_contra hcon
    push_neg at hcon
    have : (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p * (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (hthnn _)
    linarith
  have hpprime : Nat.Prime p := by
    by_contra hcon
    have hzero : (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) p = 0 := by simp only [hcon, if_false]
    linarith
  have hqprime : Nat.Prime (n + 2 * j - 2 - p) := by
    by_contra hcon
    have hzero : (fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0) (n + 2 * j - 2 - p) = 0 := by simp only [hcon, if_false]
    linarith
  have hpI' : (1 ≤ p ∧ p ≤ n) ∧ Nat.Prime p ∧ 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p := by
    simpa only [Finset.mem_filter, Finset.mem_Icc] using hpI
  have hj3 : j < 3 := by simpa only [Finset.mem_range] using hj
  have hq2 : 2 ≤ n + 2 * j - 2 - p := Nat.Prime.two_le hqprime
  have hle : p ≤ n + 2 * j - 2 := by omega
  have hcast : ((n + 2 * j - 2 - p : ℕ) : ℤ) = (n : ℤ) + 2 * (j : ℤ) - 2 - (p : ℤ) := by omega
  refine ⟨p, n + 2 * j - 2 - p, hpprime, hqprime, hpI'.2.2.1, hpI'.2.2.2, ?_⟩
  rw [hcast]
  have : 2 * (j : ℤ) - 2 ≤ 2 ∧ -(2 : ℤ) ≤ 2 * (j : ℤ) - 2 := by
    have hj3' : (j : ℤ) < 3 := by exact_mod_cast hj3
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := by positivity
    constructor <;> omega
  have habs : |(p : ℤ) + ((n : ℤ) + 2 * (j : ℤ) - 2 - (p : ℤ)) - (n : ℤ)| = |2 * (j : ℤ) - 2| := by
    congr 1
    ring
  rw [habs]
  exact abs_le.mpr ⟨this.2, this.1⟩
