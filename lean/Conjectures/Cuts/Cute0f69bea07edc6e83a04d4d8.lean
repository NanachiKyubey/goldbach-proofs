import Mathlib

open Finset

-- child 1 zh: 有限循环平移的零位相关等于交集基数，全平移总和等于两个集合基数之积。
-- child 1 en: Cyclic overlap at shift zero counts the intersection, while its sum over all shifts counts every ordered pair once.
-- child 2 zh: 整个区间的偶数哥德巴赫例外集满足平方根界，这也是取完整数字字母表时的必要条件。
-- child 2 en: Bound the unrestricted even Goldbach exceptional set on a full interval at the square-root scale, as required by the full alphabet.
-- child 3 zh: 用零位相关减去全体循环平移平均，控制数字集对哥德巴赫例外的超额，尺度取数字集规模的平方根。
-- child 3 en: Bound excess overlap with the Goldbach exceptions above its cyclic translation mean on the intrinsic square-root scale of each digit population.

theorem Conjectures.Cuts.Cute0f69bea07edc6e83a04d4d8
    (hIdentity : ∀ (Q : ℕ) (A E : Finset ℕ), 0 < Q → A ⊆ Finset.range Q → E ⊆ Finset.range Q →
      let H := fun s : ℕ => ∑ a ∈ A, ∑ e ∈ E, (if (a+Q-e) % Q = s then (1 : ℕ) else 0)
      H 0 = (A ∩ E).card ∧ (∑ s ∈ Finset.range Q, H s) = A.card * E.card)
    (hGlobal : let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n
      ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 X →
        (∀ n ∈ E, bad n) → (E.card : ℝ) ≤ K * Real.sqrt ((X : ℝ)+1))
    (hExcess : let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n
      ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ C : ℝ, 0 < C ∧
      ∃ N : ℕ, ∀ X : ℕ, N ≤ X → let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
        let Q := X+1
        ∀ E : Finset ℕ, (∀ n : ℕ, n ∈ E ↔ n ∈ Finset.Icc 1 X ∧ bad n) →
        let H := fun s : ℕ => ∑ a ∈ A, ∑ e ∈ E, (if (a+Q-e) % Q = s then (1 : ℕ) else 0)
        (H 0 : ℝ) - ((∑ s ∈ Finset.range Q, H s : ℕ) : ℝ) / (Q : ℝ) ≤ C * Real.sqrt (A.card : ℝ)) : (∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D))); let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ((@Finset.filter ℕ bad (Classical.decPred bad) A).card : ℝ) ≤ C * Real.sqrt (A.card : ℝ)) := by
  classical
  intro b hb D hDb hD
  obtain ⟨K,hK,M,hG⟩ := hGlobal
  obtain ⟨C,hC,N,hCen⟩ := hExcess b hb D hDb hD
  refine ⟨C+K,add_pos hC hK,max M N,?_⟩
  intro X hX A bad
  let Q := X+1
  let E := (Finset.Icc 1 X).filter bad
  let H := fun s : ℕ => ∑ a ∈ A, ∑ e ∈ E, (if (a+Q-e) % Q = s then (1 : ℕ) else 0)
  have Edef (n : ℕ) : n ∈ E ↔ n ∈ Finset.Icc 1 X ∧ bad n := by simp [E]
  have Esub : E ⊆ Finset.Icc 1 X := fun n hn => (Edef n).mp hn |>.1
  have hi (n : ℕ) (hn : n ∈ Finset.Icc 1 X) : n ∈ Finset.range Q := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
  have Ainc : A ⊆ Finset.range Q := fun n hn => hi n (Finset.mem_filter.mp hn).1
  have Einc : E ⊆ Finset.range Q := fun n hn => hi n (Esub hn)
  have hq : 0 < Q := Nat.succ_pos _
  obtain ⟨hZ,hS⟩ := hIdentity Q A E hq Ainc Einc
  have hbnd := hCen X ((le_max_right M N).trans hX) E Edef
  change (H 0 : ℝ) - ((∑ s ∈ Finset.range Q, H s : ℕ) : ℝ) / Q ≤ C * Real.sqrt A.card at hbnd
  change H 0 = (A ∩ E).card at hZ
  change (∑ s ∈ Finset.range Q, H s) = A.card * E.card at hS
  rw [hZ,hS,Nat.cast_mul] at hbnd
  have hE : (E.card : ℝ) ≤ K * Real.sqrt (Q : ℝ) := by
    simpa [Q] using hG X ((le_max_left M N).trans hX) E Esub (fun n hn => ((Edef n).mp hn).2)
  have hAQ : (A.card : ℝ) ≤ Q := by exact_mod_cast (Finset.card_le_card Ainc).trans_eq (Finset.card_range Q)
  have hRQ : 0 < (Q : ℝ) := by exact_mod_cast hq
  have hs := Real.sqrt_le_sqrt hAQ
  have hprod : (A.card : ℝ)*Real.sqrt Q ≤ Real.sqrt A.card * Q := by
    calc
      _ = (Real.sqrt A.card * Real.sqrt A.card) * Real.sqrt Q := by rw [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ A.card)]
      _ ≤ (Real.sqrt A.card * Real.sqrt Q) * Real.sqrt Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,Real.mul_self_sqrt hRQ.le]
  have hav : (A.card : ℝ) * E.card / Q ≤ K * Real.sqrt A.card := by
    apply (div_le_iff₀ hRQ).mpr
    calc
      _ ≤ (A.card : ℝ) * (K * Real.sqrt Q) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = K * ((A.card : ℝ) * Real.sqrt Q) := by ring
      _ ≤ K * (Real.sqrt A.card * Q) := mul_le_mul_of_nonneg_left hprod hK.le
      _ = _ := by ring
  have eqset : @Finset.filter ℕ bad (Classical.decPred bad) A = A ∩ E := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_inter,Edef]
    exact ⟨fun h => ⟨h.1,(Finset.mem_filter.mp h.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eqset,add_mul]
  linarith
