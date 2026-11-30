import Mathlib

-- child 1 zh: 精确计算 j 个取值为 1、2、4、8 的有序项之和小于 12 的元组数；自 j = 12 起该数为零。
-- child 1 en: Count the ordered j-tuples of 1, 2, 4 and 8 with sum below 12, including the zero tail from j = 12.
-- child 2 zh: 用精确计数表对高区所有 N 及每个 7 至 10 的阶数 d 一致证明误差上界 U ≤ N/1000。
-- child 2 en: Use the exact counts to bound the error U by N/1000 throughout the high range for each degree from 7 through 10.
-- child 3 zh: 在 Dirichlet GRH 下，对每个高区偶数 N 找到 7 至 10 中的阶数 d，使素数对加权主项 W 严格超过 N/1000。
-- child 3 en: Under Dirichlet GRH, find a degree from 7 through 10 for every high even N such that the weighted prime-pair sum W exceeds N/1000.

theorem Conjectures.Cuts.Cut6d26ed8b0207236fc4d083c2 :
    (∀ j : ℕ, (∑ f : Fin j → Fin 4, if (∑ i, (2 : ℕ) ^ (f i : ℕ)) < 12 then (1 : ℕ) else 0) = (fun j : ℕ => ([1, 4, 13, 35, 70, 117, 159, 148, 101, 46, 11, 1, 0] : List ℕ).getD j 0) j) →
    (∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → ∀ d : ℕ, 7 ≤ d → d ≤ 10 → let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let bad : ℕ → ℕ := fun j : ℕ => ([1, 4, 13, 35, 70, 117, 159, 148, 101, 46, 11, 1, 0] : List ℕ).getD j 0; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U ≤ (N : ℝ) / 1000) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); (N : ℝ) / 1000 < W)) →
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) → ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W)) := by
  intro h₁ h₂ h₃ hgrh N hN hEven
  obtain ⟨d, hd₁, hd₂, hW⟩ := h₃ hgrh N hN hEven
  refine ⟨d, hd₁, hd₂, ?_⟩
  have htab (j : ℕ) : ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card = (fun j : ℕ => ([1, 4, 13, 35, 70, 117, 159, 148, 101, 46, 11, 1, 0] : List ℕ).getD j 0) j := by
    simpa only [Finset.sum_boole, Nat.cast_id] using h₁ j
  have hU := h₂ N hN d hd₁ hd₂
  refine lt_of_le_of_lt ?_ hW
  simpa only [htab] using hU
