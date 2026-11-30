import Mathlib

/-! Cut of L-goldbach-cut-cfaea52227b74adf9a50171d: split the even-target range into an
initial bounded segment, a middle bounded segment, and the analytic tail. -/

-- child 1 zh: 初始有界段：目标至多一百万时的剩余条件。
-- child 1 en: Initial bounded segment: the residual condition for targets up to one million.
-- child 2 zh: 中间有界段：目标在一百万到十亿之间的剩余条件。
-- child 2 en: Middle bounded segment: the residual condition for targets between one million and one billion.
-- child 3 zh: 尾部段：目标超过十亿时的分析核心。
-- child 3 en: Tail segment: the analytic core for targets above one billion.

theorem Conjectures.Cuts.Cut1d4ff33f7557b9d3052e9548
    (h₁ : (∃ (x1 : ℕ), ∀ x2 ≥ x1, x2 ≤ (1000000 : ℕ) → Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x2 = x7 + x8 + (2 : ℕ) ^ x6 ∧ x7 + x8 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + x8)))
    (h₂ : (∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000 : ℕ) < x2 → x2 ≤ (1000000000 : ℕ) → Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x2 = x7 + x8 + (2 : ℕ) ^ x6 ∧ x7 + x8 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + x8)))
    (h₃ : (∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000000 : ℕ) < x2 → Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x2 = x7 + x8 + (2 : ℕ) ^ x6 ∧ x7 + x8 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + x8))) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → (∃ (x5 : ℕ), x2 = (4 : ℕ) * x5 + (2 : ℕ)) → ∃ (x6 : ℕ) (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x2 = x7 + x8 + (2 : ℕ) ^ x6 ∧ x7 + x8 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * (x7 + x8)) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  refine ⟨max (max a b) c, ?_⟩
  intro x2 hx hEven hmod
  have ha' : a ≤ x2 := le_trans (le_trans (le_max_left a b) (le_max_left (max a b) c)) hx
  have hb' : b ≤ x2 := le_trans (le_trans (le_max_right a b) (le_max_left (max a b) c)) hx
  have hc' : c ≤ x2 := le_trans (le_max_right (max a b) c) hx
  by_cases h1 : x2 ≤ (1000000 : ℕ)
  · exact ha x2 ha' h1 hEven hmod
  · by_cases h2 : x2 ≤ (1000000000 : ℕ)
    · exact hb x2 hb' (Nat.lt_of_not_ge h1) h2 hEven hmod
    · exact hc x2 hc' (Nat.lt_of_not_ge h2) hEven hmod
