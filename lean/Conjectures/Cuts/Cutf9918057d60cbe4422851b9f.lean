import Mathlib

/- L-goldbach-cut-586f88a31fda3e961e000440, module Conjectures.Cuts.Cutf9918057d60cbe4422851b9f.
   parent zh: 对充分大的偶数 n ≡ 4 (mod 6)，三个相邻偶目标之一具有中心素数表示。
   parent en: For every sufficiently large even n congruent to 4 modulo 6, one of the three adjacent even targets has a central prime representation.
   h₁ zh: 解析核心：对充分大的 n ≡ 4 (mod 6)，中心带内的素数对 (p,q) 精确命中三个相邻偶目标之一（p+q = n+2、n 或 n−2）。
   h₁ en: Analytic core: for sufficiently large n congruent to 4 mod 6, a prime pair (p,q) in the central band hits exactly one of the three adjacent even targets (p+q = n+2, n, or n-2).
   h₂ zh: 记账：整数 r 落在 {n, n±2} 内当且仅当 |r−n| ≤ 2。
   h₂ en: Bookkeeping: an integer r lying in {n, n±2} satisfies |r-n| <= 2.
   child 1 以精确三选一的形式给出中心带素数对；设 r = p+q，由 child 2（三分之一的情形选择）
   直接得到 |r − n| ≤ 2，即目标结论。两前提均被真实使用：child 1 提供存在性与中心带，child 2 完成窗口记账。
-/
theorem Conjectures.Cuts.Cutf9918057d60cbe4422851b9f
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ ((↑x6 : ℤ) + (↑x7 : ℤ) = (↑x2 : ℤ) + 2 ∨ (↑x6 : ℤ) + (↑x7 : ℤ) = (↑x2 : ℤ) ∨ (↑x6 : ℤ) + (↑x7 : ℤ) = (↑x2 : ℤ) - 2))
    (h₂ : ∀ (n : ℕ) (r : ℤ), r = (↑n : ℤ) + 2 ∨ r = (↑n : ℤ) ∨ r = (↑n : ℤ) - 2 → |r - (↑n : ℤ)| ≤ 2)
    :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨x1, hx1⟩ := h₁
  refine ⟨x1, fun x2 hx2 hev h4 => ?_⟩
  obtain ⟨x6, x7, hp, hq, hb1, hb2, hsum⟩ := hx1 x2 hx2 hev h4
  exact ⟨x6, x7, hp, hq, hb1, hb2, h₂ x2 _ hsum⟩
