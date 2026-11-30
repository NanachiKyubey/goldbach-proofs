import Mathlib

-- Decomposition of L-goldbach-window-thin-basis.
-- child 1 zh: 存在一个平方根规模的稀疏素数集：它与 [1,X] 交集的计数至多 C 倍根号 X。
-- child 1 en: There exists a sparse prime reservoir whose intersection with [1,X] has cardinality at most C times the square root of X.
-- child 2 zh: 任何这样的稀疏素数集都能实现短区间内的窗口界。
-- child 2 en: Any such sparse prime reservoir realizes the short-interval window bound.

theorem Conjectures.Cuts.Cutf08f290ecd7277c544745821
    (h₁ : ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ)))
    (h₂ : ∀ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → ((B ∩ (Finset.Icc 1 X : Set ℕ)).ncard : ℝ) ≤ C*Real.sqrt (X:ℝ)) → (∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (({n : ℕ | Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard : ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A))
    : (by
  classical
  exact ∃ B : Set ℕ, (∀ p ∈ B, Nat.Prime p) ∧ (∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 2≤X → (((Finset.Icc 1 X).filter (fun n : ℕ => n ∈ B)).card:ℝ)≤C*Real.sqrt (X:ℝ)) ∧ ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A) := by
  classical
  rcases h₁ with ⟨B, hPrime, hThin⟩
  refine ⟨B, hPrime, ?_, ?_⟩
  · rcases hThin with ⟨C, hCpos, hThin'⟩
    refine ⟨C, hCpos, fun X hX => ?_⟩
    have hcard : ((Finset.Icc 1 X).filter (fun n => n ∈ B)).card = (B ∩ (Finset.Icc 1 X : Set ℕ)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    rw [hcard]
    exact hThin' X hX
  · have hBound := h₂ B ⟨hPrime, hThin⟩
    intro ε hε A
    rcases hBound ε hε A with ⟨C, hCpos, T, hT⟩
    refine ⟨C, hCpos, T, fun X H hTX hHX hHlo => ?_⟩
    have hcard : ((Finset.Icc (X-H) X).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n)).card = ({n : ℕ | Even n ∧ ¬ ∃ p q : ℕ, p ∈ B ∧ Nat.Prime q ∧ p+q=n} ∩ (Finset.Icc (X-H) X : Set ℕ)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp
      tauto
    rw [hcard]
    exact hT X H hTX hHX hHlo
