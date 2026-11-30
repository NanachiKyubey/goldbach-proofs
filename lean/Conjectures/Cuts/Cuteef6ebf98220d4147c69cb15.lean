import Mathlib

-- 三路拆分：把例外计数的衰减指数 epsilon 的取值区间 (0, 1) 分成三段，
-- 每段各给一条独立的、带存在起点 N 的计数界，粘合时按 epsilon 的落点分派。
-- 之所以按指数分档：小 epsilon 需要强筛法估计，大 epsilon 只需较粗的界，
-- 两端的证明机制不同，拆开后可以各自独立攻克。
-- child 1 zh: epsilon 落在 (0, 1/3] 时的区块例外计数界
-- child 1 en: exception count bound for exponents epsilon in (0, 1/3]
-- child 2 zh: epsilon 落在 (1/3, 2/3] 时的区块例外计数界
-- child 2 en: exception count bound for exponents epsilon in (1/3, 2/3]
-- child 3 zh: epsilon 落在 (2/3, 1) 时的区块例外计数界
-- child 3 en: exception count bound for exponents epsilon in (2/3, 1)

theorem Conjectures.Cuts.Cuteef6ebf98220d4147c69cb15
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 / 3 : ℝ) → let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ); ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (h₂ : ∀ (x1 : ℝ), (1 / 3 : ℝ) < x1 → x1 ≤ (2 / 3 : ℝ) → let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ); ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1))
    (h₃ : ∀ (x1 : ℝ), (2 / 3 : ℝ) < x1 → x1 < (1 : ℝ) → let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ); ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 < (1 : ℝ) → let x4 : ℕ → Prop := fun (x4 : ℕ) => Nat.Prime x4 ∧ (x4 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x5 : ℕ → Prop := fun (x5 : ℕ) => x5 % (6 : ℕ) = (4 : ℕ) ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x4 x6 ∧ x4 (x5 - x6)}.card = (0 : ℕ); ∃ (x6 : ℕ), ∀ x7 ≥ x6, ∀ (x9 : ℕ), x7 ≤ x9 → x9 ≤ (8 : ℕ) * x7 → (↑(Finset.filter x5 (Finset.Ico (x9 * x7) ((x9 + (1 : ℕ)) * x7))).card : ℝ) ≤ (↑x7 : ℝ) ^ ((1 : ℝ) - x1)) := by
  intro x1 h0 h1
  by_cases hx : x1 ≤ (1 / 3 : ℝ)
  · exact h₁ x1 h0 hx
  · have hx1 : (1 / 3 : ℝ) < x1 := not_le.mp hx
    by_cases hx2 : x1 ≤ (2 / 3 : ℝ)
    · exact h₂ x1 hx1 hx2
    · exact h₃ x1 (not_le.mp hx2) h1
