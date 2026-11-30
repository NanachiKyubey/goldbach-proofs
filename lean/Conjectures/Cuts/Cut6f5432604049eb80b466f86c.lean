import Mathlib

/-!
Cut of `L-goldbach-cut-c324835e7d094a04dcfb958b` by removing the one-sided truncation.

child 1 zh: 逐点截断不等式 (max 0 t)^2 <= t^2：正部截断只会降低平方亏损。
child 1 en: Pointwise truncation inequality (max 0 t)^2 <= t^2: the positive-part truncation only lowers the squared deficit.

child 2 zh: 去掉正部截断后，二进区间短端窗口上归一化表示数亏损的平方和仍具有幂次节省。
child 2 en: Without the positive-part truncation, the squared normalized-deficit sum over the short-side window still has a power saving.
-/

theorem Conjectures.Cuts.Cut6f5432604049eb80b466f86c
    (h₁ : have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(x3 x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - (↑(x4 x7 x8) : ℝ) / x6 x7); ∀ (x11 x13 : ℕ), x7 x11 x13 ^ (2 : ℕ) ≤ ((x1 (Nat.log (2 : ℕ) (x11 + (2 : ℕ))) x13) - (↑(x4 x11 x13) : ℝ) / x6 x11) ^ (2 : ℕ))
    (h₂ : have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(x3 x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - (↑(x4 x7 x8) : ℝ) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, ((x1 (Nat.log (2 : ℕ) (x11 + (2 : ℕ))) x13) - (↑(x4 x11 x13) : ℝ) / x6 x11) ^ (2 : ℕ) ≤ x9 * (↑x11 : ℝ) ^ ((1 : ℝ) - x8)) :
    have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - (↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card : ℝ) / (↑x3 : ℝ)) / ((1 : ℝ) - (1 : ℝ) / (↑x3 : ℝ)) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + (↑(x3 x6).card : ℝ)) / ((↑x6 : ℝ) + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - (↑(x4 x7 x8) : ℝ) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, x7 x11 x13 ^ (2 : ℕ) ≤ x9 * (↑x11 : ℝ) ^ ((1 : ℝ) - x8) := by
  classical
  dsimp only at h₁ h₂
  dsimp only
  obtain ⟨d, C, hd, hd1, hC, N, hN⟩ := h₂
  refine ⟨d, C, hd, hd1, hC, N, ?_⟩
  intro n hn
  refine le_trans ?_ (hN n hn)
  apply Finset.sum_le_sum
  intro a ha
  exact h₁ n a
