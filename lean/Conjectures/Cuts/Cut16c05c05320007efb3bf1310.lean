import Mathlib

-- child 1 zh: 在每个允许的短窗中，对有素数和表示的目标数给出统一下界。
-- child 1 en: Uniformly lower-bound represented targets in every admissible short window.
-- child 2 zh: 将短窗内偶数目标精确分成有表示与无表示两类。
-- child 2 en: Partition the eligible even targets in a window into represented and unrepresented cases.
theorem Conjectures.Cuts.Cut16c05c05320007efb3bf1310
    (hRepresented :
      ∀ A : ℝ, 0 < A →
        ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ,
          X₀ ≤ X → H ≤ X →
          (X : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (X : ℝ)) ^ B ≤ (H : ℝ) →
          let E := (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n)
          let R := E.filter (fun n =>
            ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p))
          (R.card : ℝ) + C * (H : ℝ) / (Real.log (X : ℝ)) ^ A ≥ E.card)
    (hPartition :
      ∀ X H : ℕ,
        let E := (Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n)
        let R := E.filter (fun n =>
          ∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p))
        let F := E.filter (fun n =>
          ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))
        (E.card : ℝ) = (R.card : ℝ) + (F.card : ℝ)) :
    ∀ A : ℝ, 0 < A →
      ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ,
        X₀ ≤ X → H ≤ X →
        (X : ℝ) ^ ((7 : ℝ) / 120) * (Real.log (X : ℝ)) ^ B ≤ (H : ℝ) →
        (((Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) ≤
          C * (H : ℝ) / (Real.log (X : ℝ)) ^ A := by
  intro A hA
  obtain ⟨B, C, hB, hC, X₀, hLocal⟩ := hRepresented A hA
  refine ⟨B, C, hB, hC, X₀, ?_⟩
  intro X H hX₀ hH hScale
  have hLower := hLocal X H hX₀ hH hScale
  have hSplit := hPartition X H
  dsimp only at hLower hSplit ⊢
  have hBadEq :
      ((Finset.Icc (X - H) X).filter (fun n =>
        4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).card =
        (((Finset.Icc (X - H) X).filter (fun n => 4 ≤ n ∧ Even n)).filter
          (fun n => ∀ p ∈ Finset.range (n + 1),
            ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).card := by
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto
  rw [hBadEq]
  linarith
