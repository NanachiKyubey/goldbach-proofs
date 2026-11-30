import Mathlib
import Conjectures.Goldbach.ExceptionFourSeventhsCountingBridge

-- child 1 zh: 模四余零的坏目标个数满足任意对数幂的单侧例外上界。
-- child 1 en: Bad targets congruent to zero modulo four obey every logarithmic-power exceptional upper bound.
-- child 2 zh: 模四余二的坏目标个数满足同一对数幂的单侧例外上界。
-- child 2 en: Bad targets congruent to two modulo four obey the same logarithmic-power exceptional upper bound.

theorem Conjectures.Cuts.Cut22eb57c368fd6aae64bd46e5
    (h0 : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Icc 4 X ∧
        (4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
        ∃ k : ℕ, n = 4 * k} : ℝ) ≤ C * (X : ℝ) ^ (4 / 7 + e))
    (h2 : ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Icc 4 X ∧
        (4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
        ∃ k : ℕ, n = 4 * k + 2} : ℝ) ≤ C * (X : ℝ) ^ (4 / 7 + e)) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n;
      ∀ e : ℝ, 0 < e → ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ X : ℕ, N ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ C * (X:ℝ) ^ (4/7 + e)) := by
  classical
  dsimp only
  intro e he
  obtain ⟨C0, N0, hC0, h0X⟩ := h0 e he
  obtain ⟨C2, N2, hC2, h2X⟩ := h2 e he
  refine ⟨C0 + C2, max N0 N2, by linarith, ?_⟩
  intro X hX
  let s : Finset ℕ := Finset.Icc 4 X
  let P : ℕ → Prop := fun n => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  change ((@Finset.filter ℕ P (Classical.decPred P) s).card : ℝ) ≤ (C0 + C2) * (X : ℝ) ^ (4 / 7 + e)
  rw [Finset.filter_congr_decidable (s := s) (p := P)]
  have hsub : (s.filter P) ⊆
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)) ∪
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hP⟩ := hn
    obtain ⟨m, hm⟩ := hP.2.1
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      exact ⟨hmem, hP, ⟨k, by omega⟩⟩
    · right
      exact ⟨hmem, hP, ⟨k, by omega⟩⟩
  have hcard : (s.filter P).card ≤
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)).card +
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)).card := by
    calc (s.filter P).card
        ≤ ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)) ∪
           (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2))).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hset0 : (Set.ncard {n : ℕ | n ∈ Finset.Icc 4 X ∧ P n ∧ ∃ k : ℕ, n = 4 * k} : ℕ) =
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [s]
  have hset2 : (Set.ncard {n : ℕ | n ∈ Finset.Icc 4 X ∧ P n ∧ ∃ k : ℕ, n = 4 * k + 2} : ℕ) =
      (s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [s]
  have hb0 := h0X X (le_trans (le_max_left _ _) hX)
  have hb2 := h2X X (le_trans (le_max_right _ _) hX)
  rw [hset0] at hb0
  rw [hset2] at hb2
  have hcardR : ((s.filter P).card : ℝ) ≤
      ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)).card : ℝ) +
      ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)).card : ℝ) := by
    exact_mod_cast hcard
  have hsum : ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)).card : ℝ) +
      ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)).card : ℝ) ≤
      (C0 + C2) * (X : ℝ) ^ (4 / 7 + e) := by
    have hadd := add_le_add hb0 hb2
    calc ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k)).card : ℝ) +
        ((s.filter (fun n => P n ∧ ∃ k : ℕ, n = 4 * k + 2)).card : ℝ)
        ≤ C0 * (X : ℝ) ^ (4 / 7 + e) + C2 * (X : ℝ) ^ (4 / 7 + e) := hadd
      _ = (C0 + C2) * (X : ℝ) ^ (4 / 7 + e) := by ring
  linarith [hcardR, hsum]