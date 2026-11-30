import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
Cut of the explicit bound for moduli divisible by 4 (4 | q, 3 <= q <= 105, x >= 10^12,
error of psi(x; q, a) at most x / (3360 log x)), by passing from psi to theta.

The terms of psi(x; q, a) that are not in theta(x; q, a) come from proper prime
powers, so their total lies between 0 and psi(x) - theta(x). The verified module
Conjectures.Goldbach.ExplicitPsiSubTheta bounds this by
log 4 * sqrt x + 2 * x^(1/3) * log x. Hence a theta(x; q, a) bound whose right side
leaves exactly that room implies the parent.

Explicit bounds for primes in progressions (Bennett, Martin, O Bryant and
Rechnitzer, 2018) are stated and computed for theta(x; q, a), so the children are
phrased for theta. They split by whether the modulus is a power of two.
-/

-- child 1 zh: 模数为 2 的幂（4 | q，3 ≤ q ≤ 105）、x ≥ 10^12 时，θ(x; q, a) 的误差不超过 x/(3360 log x) − (log 4·√x + 2x^(1/3) log x)。
-- child 1 en: For moduli that are powers of two (4 | q, 3 ≤ q ≤ 105) and x ≥ 10^12, the error of theta(x; q, a) is at most x/(3360 log x) − (log 4·√x + 2x^(1/3) log x).
-- child 2 zh: 被 4 整除但不是 2 的幂的模数 3 ≤ q ≤ 105、x ≥ 10^12 时，θ(x; q, a) 满足同一误差界。
-- child 2 en: For moduli divisible by 4 that are not powers of two, 3 ≤ q ≤ 105, and x ≥ 10^12, theta(x; q, a) satisfies the same error bound.

theorem Conjectures.Cuts.Cuta379472aca8b1588dc907a16
    (hPow : ∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → (4 : ℕ) ∣ q → (∃ k : ℕ, q = 2 ^ k) → a < q → a.Coprime q → (10 : ℕ) ^ (12 : ℕ) ≤ x → |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ) - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x) - (Real.log 4 * Real.sqrt ↑x + 2 * (↑x : ℝ) ^ (1 / 3 : ℝ) * Real.log ↑x))
    (hOther : ∀ (q a x : ℕ), (3 : ℕ) ≤ q → q ≤ (105 : ℕ) → (4 : ℕ) ∣ q → ¬ (∃ k : ℕ, q = 2 ^ k) → a < q → a.Coprime q → (10 : ℕ) ^ (12 : ℕ) ≤ x → |∑ n ∈ Finset.range (x + (1 : ℕ)) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ) - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x) - (Real.log 4 * Real.sqrt ↑x + 2 * (↑x : ℝ) ^ (1 / 3 : ℝ) * Real.log ↑x)) :
    (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (4 : ℕ) ∣ x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 → |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ ↑x3 / ((3360 : ℝ) * Real.log ↑x3)) := by
  intro q a x hq3 hq105 hqo haq hcop hx
  have hθ : |∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ) - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x) - (Real.log 4 * Real.sqrt ↑x + 2 * (↑x : ℝ) ^ (1 / 3 : ℝ) * Real.log ↑x) := by
    by_cases hp : ∃ k : ℕ, q = 2 ^ k
    · exact hPow q a x hq3 hq105 hqo hp haq hcop hx
    · exact hOther q a x hq3 hq105 hqo hp haq hcop hx
  -- psi minus theta from the verified module
  have hxr : (2 : ℝ) ≤ (x : ℝ) := by
    have : (2 : ℕ) ≤ x := le_trans (by norm_num) hx
    exact_mod_cast this
  have key := Conjectures.Goldbach.ExplicitPsiSubTheta
  simp only at key
  obtain ⟨_, hub⟩ := key (x : ℝ) hxr
  rw [Nat.floor_natCast] at hub
  set G : ℝ := Real.log 4 * Real.sqrt ↑x + 2 * (↑x : ℝ) ^ (1 / 3 : ℝ) * Real.log ↑x with hG
  set Λ := ArithmeticFunction.vonMangoldt with hΛ
  -- global split of psi
  have hglob : ∑ n ∈ Finset.Icc 1 x, Λ n
      = ∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, Real.log (p : ℝ)
        + ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n), Λ n := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) Nat.Prime]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ArithmeticFunction.vonMangoldt_apply_prime hp.2
  have hD : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n), Λ n ≤ G := by
    linarith
  -- local split
  set A := (Finset.range (x + 1)).filter (fun n => n % q = a % q) with hA
  have hloc : ∑ n ∈ A, Λ n
      = ∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ)
        + ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n := by
    rw [← Finset.sum_filter_add_sum_filter_not A Nat.Prime]
    congr 1
    rw [hA, Finset.filter_filter]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ArithmeticFunction.vonMangoldt_apply_prime hp.2.2
  have hE0 : 0 ≤ ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n :=
    Finset.sum_nonneg (fun i _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hED : ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n
      ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => ¬ Nat.Prime n), Λ n := by
    rw [← Finset.sum_filter_ne_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [hA, Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, by omega⟩, hn.1.2⟩
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso
        apply hn.2
        rw [h0]
        simp
      · exact h0
    · intro i _ _
      exact ArithmeticFunction.vonMangoldt_nonneg
  have hE : ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n ≤ G := le_trans hED hD
  show |∑ n ∈ A, Λ n - ↑x / ↑q.totient| ≤ ↑x / ((3360 : ℝ) * Real.log ↑x)
  rw [hloc]
  have habs := abs_add_le
    (∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ) - ↑x / ↑q.totient)
    (∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n)
  have hre : ∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ)
        + ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n - ↑x / ↑q.totient
      = (∑ n ∈ Finset.range (x + 1) with n % q = a % q ∧ Nat.Prime n, Real.log (n : ℝ) - ↑x / ↑q.totient)
        + ∑ n ∈ A.filter (fun n => ¬ Nat.Prime n), Λ n := by
    ring
  rw [hre]
  rw [abs_of_nonneg hE0] at habs
  linarith
