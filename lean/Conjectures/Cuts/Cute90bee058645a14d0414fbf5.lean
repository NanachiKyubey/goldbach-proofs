import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 五次粗糙数的逐点刘维尔恒等式：对任意满足 1 < m 且 m < m.minFac ^ 5 的自然数 m，刘维尔函数值加上素数指示项的两倍，当 m 可表为有序三素数乘积 u * v * w 时等于 -1，否则等于 1。
-- child 1 en: Pointwise Liouville identity for fifth-rough integers: for every natural m > 1 with m < m.minFac ^ 5, liouville(m) plus twice the prime indicator of m equals 1 minus twice the indicator that m factors as an ordered product u * v * w of three primes.
-- child 2 zh: 有序三素数乘积补数上界：存在阈值 N0，使对一切充分大的偶数 n，中央五次粗糙候选集中补数可表为有序三素数乘积 u * v * w 的候选个数乘以 5 不超过候选总数。
-- child 2 en: Ordered prime-triple complement bound: there exists N0 such that for every sufficiently large even n, five times the number of central fifth-rough candidates whose complement factors as an ordered product u * v * w of three primes is at most the candidate count.

theorem Conjectures.Cuts.Cute90bee058645a14d0414fbf5
    (h₁ : ∀ (m : ℕ), (1 : ℕ) < m → m < m.minFac ^ (5 : ℕ) →
      (ArithmeticFunction.liouville m : ℝ) + (if Nat.Prime m then (2 : ℝ) else (0 : ℝ)) =
        (1 : ℝ) - (if ∃ u ∈ Finset.Icc (2 : ℕ) m, ∃ v ∈ Finset.Icc u m, ∃ w ∈ Finset.Icc v m,
          Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ m = u * v * w then (2 : ℝ) else (0 : ℝ)))
    (h₂ : ∃ (N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n → Even n →
      (5 : ℝ) * ({p ∈ {p ∈ Finset.range n | Nat.Prime p ∧ n < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * n ∧ (1 : ℕ) < n - p ∧ n < (n - p).minFac ^ (5 : ℕ)} |
        ∃ u ∈ Finset.Icc (2 : ℕ) (n - p), ∃ v ∈ Finset.Icc u (n - p), ∃ w ∈ Finset.Icc v (n - p),
          Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ n - p = u * v * w}.card : ℝ) ≤
      ({p ∈ Finset.range n | Nat.Prime p ∧ n < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * n ∧ (1 : ℕ) < n - p ∧ n < (n - p).minFac ^ (5 : ℕ)}.card : ℝ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (3 : ℝ) * ↑{x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)}.card ≤ (5 : ℝ) * ∑ x5 ∈ Finset.range x2 with Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ), ↑(ArithmeticFunction.liouville (x2 - x5)) + (10 : ℝ) * ↑{x5 ∈ {x5 ∈ Finset.range x2 | Nat.Prime x5 ∧ x2 < (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x5 ∧ x2 < (x2 - x5).minFac ^ (5 : ℕ)} | Nat.Prime (x2 - x5)}.card) := by
  obtain ⟨N₀, hN₀⟩ := h₂
  refine ⟨N₀, fun n hn hEven => ?_⟩
  let C : Finset ℕ :=
    {p ∈ Finset.range n | Nat.Prime p ∧ n < (3 : ℕ) * p ∧ (3 : ℕ) * p < (2 : ℕ) * n ∧
      (1 : ℕ) < n - p ∧ n < (n - p).minFac ^ (5 : ℕ)}
  have hrow : ∀ p ∈ C,
      (5 : ℝ) * (ArithmeticFunction.liouville (n - p) : ℝ) +
        (if Nat.Prime (n - p) then (10 : ℝ) else (0 : ℝ)) =
      (5 : ℝ) - (if ∃ u ∈ Finset.Icc (2 : ℕ) (n - p), ∃ v ∈ Finset.Icc u (n - p),
          ∃ w ∈ Finset.Icc v (n - p),
          Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ n - p = u * v * w
        then (10 : ℝ) else (0 : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_range, hp_prime, _, _, hm1, hm5_n⟩
    have hp_lt : p < n := Finset.mem_range.mp hp_range
    have hp_pos : 0 < p := hp_prime.pos
    have hmn : n - p < n := by omega
    have hm5 : n - p < (n - p).minFac ^ (5 : ℕ) := lt_trans hmn hm5_n
    have hid := h₁ (n - p) hm1 hm5
    have hmul : (5 : ℝ) * ((ArithmeticFunction.liouville (n - p) : ℝ) +
        (if Nat.Prime (n - p) then (2 : ℝ) else (0 : ℝ))) =
      (5 : ℝ) * ((1 : ℝ) - (if ∃ u ∈ Finset.Icc (2 : ℕ) (n - p), ∃ v ∈ Finset.Icc u (n - p),
          ∃ w ∈ Finset.Icc v (n - p),
          Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ n - p = u * v * w
        then (2 : ℝ) else (0 : ℝ))) := by
      rw [hid]
    split_ifs at hmul ⊢ <;> linarith
  have hsum_ite : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ p ∈ C, (if P p then (10 : ℝ) else (0 : ℝ))) =
        (10 : ℝ) * ((C.filter P).card : ℝ) := by
    intro P _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum := Finset.sum_congr rfl hrow
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul,
      hsum_ite (fun p => Nat.Prime (n - p)),
      hsum_ite (fun p => ∃ u ∈ Finset.Icc (2 : ℕ) (n - p), ∃ v ∈ Finset.Icc u (n - p),
        ∃ w ∈ Finset.Icc v (n - p), Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ n - p = u * v * w)] at hsum
  have hbound : (5 : ℝ) * ((C.filter (fun p =>
      ∃ u ∈ Finset.Icc (2 : ℕ) (n - p), ∃ v ∈ Finset.Icc u (n - p),
        ∃ w ∈ Finset.Icc v (n - p),
        Nat.Prime u ∧ Nat.Prime v ∧ Nat.Prime w ∧ n - p = u * v * w)).card : ℝ) ≤ (C.card : ℝ) :=
    hN₀ n hn hEven
  change (3 : ℝ) * (C.card : ℝ) ≤
    (5 : ℝ) * (∑ x5 ∈ C, (ArithmeticFunction.liouville (n - x5) : ℝ)) +
      (10 : ℝ) * ((C.filter (fun x5 => Nat.Prime (n - x5))).card : ℝ)
  linarith
