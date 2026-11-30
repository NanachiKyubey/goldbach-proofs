import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 偶数起点的二倍区间孪生对下界：对每个偶数 x2 ≥ 2，x2 除以 log x2 的平方不超过区间 (x2, 2x2] 中满足 p 与 p+2 均为素数的 p 的个数。
-- child 1 en: Even-start dyadic twin-pair lower bound: for every even x2 at least 2, x2 over the square of log x2 is at most the number of p in (x2, 2x2] with p and p+2 both prime.
-- child 2 zh: 奇数起点的二倍区间孪生对下界：对每个奇数 x2 ≥ 3，同一归一化计数下界成立。
-- child 2 en: Odd-start dyadic twin-pair lower bound: for every odd x2 at least 3, the same normalized counting lower bound holds.
-- 取 x1 = 2：任意 x2 ≥ 2 必为偶数或奇数，两支合并即得冻结结论；整数非负性子句由 Nat.cast 的非负性平凡推出。

theorem Conjectures.Cuts.Cuteb36ca320a33642d7f64dd6b
    (h_even : ∀ (x2 : ℕ), Even x2 → (2 : ℕ) ≤ x2 →
      (x2 : ℝ) / Real.log (x2 : ℝ) ^ (2 : ℕ) ≤
        ((Finset.Ioc x2 ((2 : ℕ) * x2)).filter
          (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))).card)
    (h_odd : ∀ (x2 : ℕ), Odd x2 → (3 : ℕ) ≤ x2 →
      (x2 : ℝ) / Real.log (x2 : ℝ) ^ (2 : ℕ) ≤
        ((Finset.Ioc x2 ((2 : ℕ) * x2)).filter
          (fun x4 => Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ)))).card) :
    (∃ (x1 : ℕ), (∀ (x2 : ℕ), (0 : ℤ) ≤ ↑x2) ∧ ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  refine ⟨2, ?_, ?_⟩
  · intro x2
    exact_mod_cast (Nat.zero_le x2)
  · intro x2 hx
    by_cases he : Even x2
    · exact h_even x2 he hx
    · have ho : Odd x2 := Nat.not_even_iff_odd.mp he
      have h3 : (3 : ℕ) ≤ x2 := by
        rcases ho with ⟨k, hk⟩
        omega
      exact h_odd x2 ho h3
