import Mathlib

-- child 1 zh: 参数范围 eps 不超过一时的三次平衡例外界（中心窗口的短素数和）。
-- child 1 en: The cubic balanced exceptional bound for the parameter range eps at most one.
-- child 2 zh: 参数范围 eps 大于一时的同一例外界。
-- child 2 en: The same exceptional bound for the parameter range eps above one.

theorem Conjectures.Cuts.Cutb6daa1c0796af14bbd3a52d7
    (h1 : ∀ (P : Polynomial ℤ), P.natDegree = 3 → 0 < P.leadingCoeff → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → let bad := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2; (Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧ bad n} : ℝ) ≤ C * (N : ℝ) ^ ((5 : ℝ) / 8 + ε))
    (h2 : ∀ (P : Polynomial ℤ), P.natDegree = 3 → 0 < P.leadingCoeff → ∀ (ε : ℝ), 1 < ε → ∃ (C : ℝ), 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → let bad := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2; (Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧ bad n} : ℝ) ≤ C * (N : ℝ) ^ ((5 : ℝ) / 8 + ε)) :
    (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree=3 → 0<P.leadingCoeff → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 2≤N → let bad := fun n : ℕ => let m := 2*P.eval (n:ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p:ℤ)+(q:ℤ)=m ∧ |(p:ℤ)-(q:ℤ)|^3 ≤ m^2; (((Finset.Icc 1 N).filter bad).card:ℝ) ≤ C*(N:ℝ)^((5:ℝ)/8+ε)) := by
  classical
  intro P hdeg hlead ε hε
  let badfn : ℕ → Prop := fun n : ℕ => let m := 2 * P.eval (n : ℤ); ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ (p : ℤ) + (q : ℤ) = m ∧ |(p : ℤ) - (q : ℤ)| ^ 3 ≤ m ^ 2
  have hcard : ∀ (N : ℕ),
      (Finset.filter badfn (Finset.Icc 1 N)).card
        = Set.ncard {n : ℕ | n ∈ Finset.Icc 1 N ∧ badfn n} := by
    intro N
    have hset : (↑(Finset.filter badfn (Finset.Icc 1 N)) : Set ℕ)
        = {n : ℕ | n ∈ Finset.Icc 1 N ∧ badfn n} := by
      ext n
      simp
    rw [← hset, Set.ncard_coe_finset]
  by_cases hsmall : ε ≤ 1
  · obtain ⟨C, hCpos, hC⟩ := h1 P hdeg hlead ε hε hsmall
    refine ⟨C, hCpos, ?_⟩
    intro N hN
    dsimp only
    change ((Finset.filter badfn (Finset.Icc 1 N)).card : ℝ)
      ≤ C * (N : ℝ) ^ ((5 : ℝ) / 8 + ε)
    rw [hcard N]
    simpa only [badfn] using hC N hN
  · obtain ⟨C, hCpos, hC⟩ := h2 P hdeg hlead ε (by linarith)
    refine ⟨C, hCpos, ?_⟩
    intro N hN
    dsimp only
    change ((Finset.filter badfn (Finset.Icc 1 N)).card : ℝ)
      ≤ C * (N : ℝ) ^ ((5 : ℝ) / 8 + ε)
    rw [hcard N]
    simpa only [badfn] using hC N hN
