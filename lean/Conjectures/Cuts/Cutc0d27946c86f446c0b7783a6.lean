import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 对被三整除的大偶数和两个奇加数，中心范围及误差至多二等价于中心闭区间限制与三个相邻偶数和之一。
-- child 1 en: For large even multiples of three and odd summands, the central inequalities and radius-two error are equivalent to a closed interval and three exact target sums.
-- child 2 zh: 对模二十四余六的充分大整数，三个候选和中至少一个可由两个素数表示，且第一个素数在原整数的中心闭区间内。
-- child 2 en: For all sufficiently large n congruent to six modulo twenty-four, at least one of the three targets has a prime pair whose first member is central for n.

theorem Conjectures.Cuts.Cutc0d27946c86f446c0b7783a6
    (bridge : ∀ n p q : ℕ, 24 ≤ n → Even n → 3 ∣ n → Odd p → Odd q →
      ((3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p ∧ |(p : ℤ) + (q : ℤ) - (n : ℤ)| ≤ 2) ↔
        (n / 3 ≤ p ∧ p ≤ (2 * n) / 3 ∧
          (p + q = n - 2 ∨ p + q = n ∨ p + q = n + 2))))
    (hit : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % (24 : ℕ) = (6 : ℕ) →
      ∃ t : ℕ, (t = n - 2 ∨ t = n ∨ t = n + 2) ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n / 3 ≤ p ∧ p ≤ (2 * n) / 3 ∧ p + q = t) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (0 : ℕ) → ¬x2 % (12 : ℕ) = (0 : ℕ) → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x8 ∧ |(↑x8 : ℤ) + (↑x9 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨N, hits⟩ := hit
  refine ⟨max N 24, ?_⟩
  intro n hn he h6 _h12 h24
  have hlarge : 24 ≤ n := (le_max_right N 24).trans hn
  have hthree : 3 ∣ n := dvd_trans (by decide : 3 ∣ 6) (Nat.dvd_of_mod_eq_zero h6)
  obtain ⟨t, ht, p, q, hp, hq, hlo, hhi, hpq⟩ := hits n ((le_max_left N 24).trans hn) h24
  rw [← hpq] at ht
  have hp3 : 3 ≤ p := by omega
  have hq3 : 3 ≤ q := by
    rcases ht with h | h | h <;> omega
  refine ⟨p, q, hp, hq, ?_⟩
  exact (bridge n p q hlarge he hthree (hp.odd_iff.mpr hp3) (hq.odd_iff.mpr hq3)).2
    ⟨hlo, hhi, ht⟩
