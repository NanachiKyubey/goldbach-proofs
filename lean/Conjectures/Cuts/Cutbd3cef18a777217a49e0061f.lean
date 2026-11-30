import Mathlib

-- child 1 zh: 每个充分大的倍增区间可统一选取至少为 X 的十分之一次幂的一半的筛截点。除幂节省的例外，满足粗糙性条件的有序陈素数对超过 X 的二十分之十九次幂。
-- child 1 en: For each sufficiently large dyadic block, choose a common roughness cutoff at least half the tenth root of X. Outside a power-saving exceptional set, the ordered Chen-pair count exceeds X to the power nineteen twentieths.
-- child 2 zh: 在同一尺度下，共因子损失上界加一个对角项最终不超过 X 的二十分之十九次幂。该上界只依赖区间与截点。
-- child 2 en: Uniformly on those blocks and cutoffs, the common-divisor loss budget plus one diagonal pair is eventually at most X to the power nineteen twentieths.

theorem Conjectures.Cuts.Cutbd3cef18a777217a49e0061f
    (mass :
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∃ R : ℕ, 0 < R ∧ (X : ℝ) ^ (1/10 : ℝ) / 2 ≤ (R : ℝ) ∧
          (((Finset.Icc X (2*X)).filter (fun n : ℕ =>
            n ≡ 4 [MOD 6] ∧
              (((Finset.range (n+1)).filter (fun p : ℕ =>
                (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧
                (Nat.Prime (n-p) ∧ (n-p+2).primeFactorsList.length ≤ 2) ∧
                R ≤ (p+2).minFac)).card : ℝ) ≤ (X : ℝ) ^ (19/20 : ℝ))).card : ℝ) ≤
            C * (X : ℝ) ^ (1-δ))
    (budget : ∃ T : ℕ, ∀ X n R : ℕ, T ≤ X → X ≤ n → n ≤ 2*X → 0 < R →
      (X : ℝ) ^ (1/10 : ℝ) / 2 ≤ (R : ℝ) →
      ((Nat.log 2 (n+4) * ((n+2)/R+1) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (19/20 : ℝ)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ Finset.range (x2 + (1 : ℕ)) | x1 x4 ∧ x1 (x2 - x4) ∧ x4 ≠ x2 - x4 ∧ x3 ≤ (x4 + (2 : ℕ)).minFac}; ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, ∃ (x8 : ℕ), (0 : ℕ) < x8 ∧ (↑{x9 ∈ Finset.Icc x6 ((2 : ℕ) * x6) | x9 % (6 : ℕ) = (4 : ℕ) ∧ (x2 x9 x8).card ≤ Nat.log (2 : ℕ) (x9 + (4 : ℕ)) * ((x9 + (2 : ℕ)) / x8 + (1 : ℕ))}.card : ℝ) ≤ x4 * (↑x6 : ℝ) ^ ((1 : ℝ) - x3)) := by
  let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let V := fun n R : ℕ => (Finset.range (n+1)).filter
    (fun p => ch p ∧ ch (n-p) ∧ R ≤ (p+2).minFac)
  let U := fun n R : ℕ => (Finset.range (n+1)).filter
    (fun p => ch p ∧ ch (n-p) ∧ p ≠ n-p ∧ R ≤ (p+2).minFac)
  obtain ⟨δ, C, hδ, hδ1, hC, T, hm⟩ := mass
  obtain ⟨T', hb⟩ := budget
  refine ⟨δ, C, hδ, hδ1, hC, max T T', ?_⟩
  intro X hX
  obtain ⟨R, hR, hRlow, hbound⟩ := hm X (le_trans (le_max_left _ _) hX)
  refine ⟨R, hR, ?_⟩
  change (((Finset.Icc X (2*X)).filter (fun n => Nat.mod n 6 = 4 ∧
    (U n R).card ≤ Nat.log 2 (n+4) * ((n+2)/R+1))).card : ℝ) ≤ _
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hbound
  intro n hn
  obtain ⟨hnI, hn6, hncard⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
  refine Finset.mem_filter.mpr ⟨hnI, hn6, ?_⟩
  have hsub : V n R ⊆ insert (n/2) (U n R) := by
    intro p hp
    obtain ⟨hpR, hpc, hqc, hr⟩ := Finset.mem_filter.mp hp
    have hpn : p ≤ n := by simpa using Finset.mem_range.mp hpR
    by_cases he : p = n-p
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpR, hpc, hqc, he, hr⟩))
  have hcard : (V n R).card ≤ (U n R).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc
    ((V n R).card : ℝ) ≤ ((Nat.log 2 (n+4) * ((n+2)/R+1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard.trans (Nat.add_le_add_right hncard 1)
    _ ≤ _ := hb X n R (le_trans (le_max_right _ _) hX) hnlo hnhi hR hRlow
