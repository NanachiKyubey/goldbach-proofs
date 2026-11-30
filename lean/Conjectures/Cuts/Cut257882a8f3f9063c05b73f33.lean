import Mathlib

-- child 1 zh: 模四余零的偶数目标中，不能被两个强制陈素数表示的数量具有固定的幂节省上界。
-- child 1 en: Among even targets congruent to zero modulo four, the count without a two-forced-Chen-prime representation has a fixed power-saving bound.
-- child 2 zh: 模四余二的偶数目标具有同一幂节省上界。
-- child 2 en: Even targets congruent to two modulo four have the same power-saving bound.

theorem Conjectures.Cuts.Cut257882a8f3f9063c05b73f33
    (h0 : by
  classical
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (Set.ncard {m : ℕ | m ∈ Finset.Icc 4 X ∧ (Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m) ∧ ∃ k : ℕ, m = 4 * k} : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ)))
    (h2 : by
  classical
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (Set.ncard {m : ℕ | m ∈ Finset.Icc 4 X ∧ (Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m) ∧ ∃ k : ℕ, m = 4 * k + 2} : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) :
    (by
  classical
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) := by
  classical
  obtain ⟨C0, hC0, h0X⟩ := h0
  obtain ⟨C2, hC2, h2X⟩ := h2
  refine ⟨C0 + C2, by linarith, ?_⟩
  intro X hX
  let s : Finset ℕ := Finset.Icc 4 X
  let okk : ℕ → Prop := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  let P : ℕ → Prop := fun m => Even m ∧ ¬ ∃ p q : ℕ, okk p ∧ okk q ∧ p+q=m
  dsimp only
  change (((Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < q ∧ Nat.Prime q ∧ ¬ 9 ∣ q+2 ∧ ((q+2)/(if 3 ∣ q+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ p+q=m)).card : ℝ) ≤ (C0 + C2) * (X : ℝ) ^ (1 - (1/10000 : ℝ))
  rw [Finset.filter_congr_decidable (s := s) (p := P)]
  have hsub : (s.filter P) ⊆
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)) ∪
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_union] at hm ⊢
    obtain ⟨hmem, hP⟩ := hm
    obtain ⟨t, ht⟩ := hP.1
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      exact ⟨hmem, hP, ⟨k, by omega⟩⟩
    · right
      exact ⟨hmem, hP, ⟨k, by omega⟩⟩
  have hcard : (s.filter P).card ≤
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)).card +
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)).card := by
    calc (s.filter P).card
        ≤ ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)) ∪
           (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2))).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hset0 : (Set.ncard {m : ℕ | m ∈ Finset.Icc 4 X ∧ P m ∧ ∃ k : ℕ, m = 4 * k} : ℕ) =
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext m
    simp [s]
  have hset2 : (Set.ncard {m : ℕ | m ∈ Finset.Icc 4 X ∧ P m ∧ ∃ k : ℕ, m = 4 * k + 2} : ℕ) =
      (s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext m
    simp [s]
  have hb0 := h0X X hX
  have hb2 := h2X X hX
  rw [hset0] at hb0
  rw [hset2] at hb2
  have hcardR : ((s.filter P).card : ℝ) ≤
      ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)).card : ℝ) +
      ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)).card : ℝ) := by
    exact_mod_cast hcard
  have hsum : ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)).card : ℝ) +
      ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)).card : ℝ) ≤
      (C0 + C2) * (X : ℝ) ^ (1 - (1/10000 : ℝ)) := by
    have hadd := add_le_add hb0 hb2
    calc ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k)).card : ℝ) +
        ((s.filter (fun m => P m ∧ ∃ k : ℕ, m = 4 * k + 2)).card : ℝ)
        ≤ C0 * (X : ℝ) ^ (1 - (1/10000 : ℝ)) + C2 * (X : ℝ) ^ (1 - (1/10000 : ℝ)) := hadd
      _ = (C0 + C2) * (X : ℝ) ^ (1 - (1/10000 : ℝ)) := by ring
  linarith [hcardR, hsum]
