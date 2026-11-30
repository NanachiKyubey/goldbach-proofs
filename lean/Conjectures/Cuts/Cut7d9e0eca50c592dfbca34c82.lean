import Mathlib

-- child 1 zh: 立方括号存在性：对任意下界 N，存在 x2 大于 N 与立方根上界 x3，使 4*x2^2+1 落在 (x3-1)^3 与 x3^3 之间。
-- child 1 en: Cube-bracket existence: for every lower bound N there are x2 above N and a cube ceiling x3 with 4*x2^2+1 between (x3-1)^3 and x3^3.
-- child 2 zh: 中段首素因子预算：对满足上述立方括号的 x2 与 x3，区间 (x2/2, x2] 上分离半素数的个数不超过大最小因子个数的 7/20。
-- child 2 en: Middle first-factor budget: for x2 and x3 meeting that cube bracket, the separated semiprimes on (x2/2, x2] number at most 7/20 of those with a large least prime factor.

theorem Conjectures.Cuts.Cut7d9e0eca50c592dfbca34c82
    (h₁ : ∀ (N : ℕ), ∃ (x2 : ℕ) (x3 : ℕ), N < x2 ∧ (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ≤ x3 ^ (3 : ℕ) ∧ (x3 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ))
    (h₂ : ∀ (x2 x3 : ℕ), (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ≤ x3 ^ (3 : ℕ) → (x3 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) → ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | (2 : ℕ) * x3 < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ Nat.Prime (((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac) ∧ x2 / Nat.log (2 : ℕ) ((2 : ℕ) + x2) ^ (2 : ℕ) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac - ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card ≤ (7 / 20 : ℝ) * ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | Nat.nthRoot (5 : ℕ) (x2 ^ (2 : ℕ)) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card) : (∀ (x1 : ℕ), ∃ (x2 : ℕ) (x3 : ℕ), x1 < x2 ∧ (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ≤ x3 ^ (3 : ℕ) ∧ (x3 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x2 ^ (2 : ℕ) + (1 : ℕ) ∧ ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | (2 : ℕ) * x3 < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac ∧ Nat.Prime (((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac) ∧ x2 / Nat.log (2 : ℕ) ((2 : ℕ) + x2) ^ (2 : ℕ) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)) / ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac - ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card ≤ (7 / 20 : ℝ) * ↑{x4 ∈ Finset.Ioc (x2 / (2 : ℕ)) x2 | Nat.nthRoot (5 : ℕ) (x2 ^ (2 : ℕ)) < ((4 : ℕ) * x4 ^ (2 : ℕ) + (1 : ℕ)).minFac}.card) := by
  intro x1
  obtain ⟨x2, x3, hx2, hb1, hb2⟩ := h₁ x1
  exact ⟨x2, x3, hx2, hb1, hb2, h₂ x2 x3 hb1 hb2⟩
