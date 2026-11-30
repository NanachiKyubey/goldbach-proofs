import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

open scoped BigOperators

-- child 1 zh: 存在固定指数 τ 满足 5/12 ≤ τ < 1/2，使得对每个充分大的偶数 n，最小质因子至少为 n 的 τ 次幂的部分至多占终筛体积的千分之一。
-- child 1 en: For some fixed exponent in [5/12,1/2), the upper factor range contributes at most one thousandth of the terminal sieve volume for every sufficiently large even target.
-- child 2 zh: 对每个充分大的偶数 n，最小质因子低于 n 的 5/12 次幂的部分至多占终筛体积的百分之三十一。
-- child 2 en: The factor range below n to the power 5/12 contributes at most 31 percent of the terminal sieve volume for every sufficiently large even target.
-- child 3 zh: 对每个固定指数 5/12 ≤ τ < 1/2 和每个充分大的偶数 n，最小质因子介于 n 的 5/12 次幂和 n 的 τ 次幂之间的部分至多占终筛体积的千分之二百八十九，含下端点且不含上端点。
-- child 3 en: For each fixed exponent τ in [5/12,1/2), the half-open factor range from n to the power 5/12 to n to the power τ contributes at most 289 thousandths of the terminal sieve volume for every sufficiently large even target.

theorem Conjectures.Cuts.Cut625e1ea27c62633d3eaf5975
  (hHigh :
    have I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) (2 * n / 3)
    have S : ℕ → Finset ℕ := fun n => (I n).filter fun u =>
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac ∧ Nat.Prime u.minFac ∧
        Nat.Prime (u / u.minFac) ∧ Nat.Prime (n - u) ∧ 100 < u.minFac
    have V : ℕ → ℝ := fun n => ((I n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
    ∃ τ : ℝ, 5 / 12 ≤ τ ∧ τ < 1 / 2 ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
      (((S n).filter fun u => (n : ℝ) ^ τ ≤ (u.minFac : ℝ)).card : ℝ) ≤ (1 / 1000 : ℝ) * V n)
  (hLow :
    have I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) (2 * n / 3)
    have S : ℕ → Finset ℕ := fun n => (I n).filter fun u =>
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac ∧ Nat.Prime u.minFac ∧
        Nat.Prime (u / u.minFac) ∧ Nat.Prime (n - u) ∧ 100 < u.minFac
    have V : ℕ → ℝ := fun n => ((I n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      (((S n).filter fun u => (u.minFac : ℝ) < (n : ℝ) ^ (5 / 12 : ℝ)).card : ℝ) ≤
        (31 / 100 : ℝ) * V n)
  (hMiddle :
    have I : ℕ → Finset ℕ := fun n => Finset.Icc ((n + 2) / 3) (2 * n / 3)
    have S : ℕ → Finset ℕ := fun n => (I n).filter fun u =>
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < u.minFac ∧ Nat.Prime u.minFac ∧
        Nat.Prime (u / u.minFac) ∧ Nat.Prime (n - u) ∧ 100 < u.minFac
    have V : ℕ → ℝ := fun n => ((I n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
      ∏ p ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ p ∣ n, (1 - 2 / (p : ℝ))
    ∀ τ : ℝ, 5 / 12 ≤ τ → τ < 1 / 2 → ∃ N : ℕ, ∀ n ≥ N, Even n →
      (((S n).filter fun u => (n : ℝ) ^ (5 / 12 : ℝ) ≤ (u.minFac : ℝ) ∧
          (u.minFac : ℝ) < (n : ℝ) ^ τ).card : ℝ) ≤ (289 / 1000 : ℝ) * V n) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9) ∧ (100 : ℕ) < x9.minFac}.card : ℝ) ≤ (15 / 25 : ℝ) * x4 x6) := by
  intro x1 x2 x3 x4
  obtain ⟨τ, hτlo, hτhi, T, hTail⟩ := hHigh
  obtain ⟨L, hLower⟩ := hLow
  obtain ⟨M, hMid⟩ := hMiddle τ hτlo hτhi
  refine ⟨max (max L M) T, fun n hn hnEven => ?_⟩
  have hnL := (le_max_left L M).trans ((le_max_left (max L M) T).trans hn)
  have hnM := (le_max_right L M).trans ((le_max_left (max L M) T).trans hn)
  have hnT := (le_max_right (max L M) T).trans hn
  let S := (x3 n).filter (fun u => (n - u).Prime ∧ 100 < u.minFac)
  let R := S.filter (fun u => (n : ℝ) ^ (5 / 12 : ℝ) ≤ (u.minFac : ℝ))
  have hS : S = (x1 n).filter (fun u =>
      x2 n < u.minFac ∧ u.minFac.Prime ∧ (u / u.minFac).Prime ∧
        (n - u).Prime ∧ 100 < u.minFac) := by
    ext u
    simp only [S, x3, Finset.mem_filter, and_assoc]
  have hUpper : ((R.filter fun u => (n : ℝ) ^ τ ≤ (u.minFac : ℝ)).card : ℝ) ≤
      (1 / 1000 : ℝ) * x4 n := by
    calc
      _ ≤ ((S.filter fun u => (n : ℝ) ^ τ ≤ (u.minFac : ℝ)).card : ℝ) := by
        exact Nat.cast_le.mpr (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      _ ≤ _ := by
        rw [hS]
        exact hTail n hnT hnEven
  have hLowerBound : ((S.filter fun u => (u.minFac : ℝ) < (n : ℝ) ^ (5 / 12 : ℝ)).card : ℝ) ≤
      (31 / 100 : ℝ) * x4 n := by
    rw [hS]
    exact hLower n hnL hnEven
  have hMiddleBound : ((R.filter fun u => (u.minFac : ℝ) < (n : ℝ) ^ τ).card : ℝ) ≤
      (289 / 1000 : ℝ) * x4 n := by
    have hMiddleSet : R.filter (fun u => (u.minFac : ℝ) < (n : ℝ) ^ τ) =
        S.filter (fun u => (n : ℝ) ^ (5 / 12 : ℝ) ≤ (u.minFac : ℝ) ∧
          (u.minFac : ℝ) < (n : ℝ) ^ τ) := by
      ext u
      simp only [R, Finset.mem_filter, and_assoc]
    rw [hMiddleSet, hS]
    exact hMid n hnM hnEven
  have hOuter := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun u => (n : ℝ) ^ (5 / 12 : ℝ) ≤ (u.minFac : ℝ))
  have hOuterReal : (R.card : ℝ) +
      ((S.filter fun u => (u.minFac : ℝ) < (n : ℝ) ^ (5 / 12 : ℝ)).card : ℝ) = (S.card : ℝ) := by
    simp only [not_le] at hOuter
    exact_mod_cast hOuter
  have hInner := Finset.card_filter_add_card_filter_not (s := R)
    (p := fun u => (n : ℝ) ^ τ ≤ (u.minFac : ℝ))
  have hInnerReal : ((R.filter fun u => (n : ℝ) ^ τ ≤ (u.minFac : ℝ)).card : ℝ) +
      ((R.filter fun u => (u.minFac : ℝ) < (n : ℝ) ^ τ).card : ℝ) = (R.card : ℝ) := by
    simp only [not_le] at hInner
    exact_mod_cast hInner
  change (S.card : ℝ) ≤ (15 / 25 : ℝ) * x4 n
  rw [← hOuterReal, ← hInnerReal]
  linarith only [hUpper, hLowerBound, hMiddleBound]
