import Mathlib

-- child 1 zh: 对模 3 为零的偶数目标，限制第一、第二素数分别同余于第二移位的负值和正值，证明例外集幂节省。
-- child 1 en: For even targets divisible by 3, prove a power saving in the exceptional set with the two primes in residue classes minus k and k.
-- child 2 zh: 对模 3 同余于第二移位负值的偶数目标，限制两个素数都同余于第二移位，证明例外集幂节省。
-- child 2 en: For even targets congruent to minus k modulo 3, prove a power saving in the exceptional set with both primes congruent to k.

theorem Conjectures.Cuts.Cut7bd27bfc697cdb58cea66fdd
    (opposite :
      let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      let paired := fun (n : ℕ) (h k : ℤ) => (reps n h k).filter (fun p : ℕ =>
        Int.ModEq 3 (p : ℤ) (-k) ∧ Int.ModEq 3 ((n - p : ℕ) : ℤ) k)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ (3 : ℤ) ∣ (n : ℤ) ∧ (paired n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ))
    (same :
      let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      let paired := fun (n : ℕ) (h k : ℤ) => (reps n h k).filter (fun p : ℕ =>
        Int.ModEq 3 (p : ℤ) k ∧ Int.ModEq 3 ((n - p : ℕ) : ℤ) k)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ (3 : ℤ) ∣ (n : ℤ) + k ∧ (paired n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ)) :
    (have x1 : ℕ → ℤ → ℤ → Finset ℕ := fun (x1 : ℕ) (x2 x3 : ℤ) => {x4 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime (x1 - x4) ∧ (1 : ℤ) < (↑x4 : ℤ) + x2 ∧ (1 : ℤ) < (↑(x1 - x4) : ℤ) + x3 ∧ ((↑x4 : ℤ) + x2).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x1 - x4) : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x2 : ℕ),   ∃ (x3 : ℝ),     (0 : ℝ) < x3 ∧       x3 < (1 : ℝ) ∧         ∃ (x4 : ℕ),           ∀ (x5 : ℕ),             x4 ≤ x5 →               ∀ (x7 x8 : ℤ),                 x7 ≠ (0 : ℤ) →                   x8 ≠ (0 : ℤ) →                     Even x7 →                       Even x8 →                         (↑x7.natAbs : ℝ) ≤ Real.log (↑x5 : ℝ) ^ x2 →                           (↑x8.natAbs : ℝ) ≤ Real.log (↑x5 : ℝ) ^ x2 →                             (3 : ℤ) ∣ x7 →                               ¬(3 : ℤ) ∣ x8 →                                 let x17 : ℕ → Prop := fun (x17 : ℕ) => Even x17 ∧ ¬(3 : ℤ) ∣ (↑x17 : ℤ) - x8 ∧ (x1 x17 x7 x8).card = (0 : ℕ);                                 (↑(Finset.filter x17 (Finset.Icc (4 : ℕ) x5)).card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro reps H
  obtain ⟨d₀, hd₀, hd₀one, T₀, bound₀⟩ := opposite H
  obtain ⟨d₁, hd₁, hd₁one, T₁, bound₁⟩ := same H
  let m := min d₀ d₁
  let d := m / 2
  have hm₀ : m ≤ d₀ := min_le_left _ _
  have hm₁ : m ≤ d₁ := min_le_right _ _
  have hd : 0 < d := half_pos (lt_min hd₀ hd₁)
  have hdOne : d < 1 := by
    dsimp only [d]
    linarith only [hm₀, hd₀one]
  let threshold := ⌈(2 : ℝ) ^ (1 / d)⌉₊
  refine ⟨d, hd, hdOne, max 1 (max T₀ (max T₁ threshold)), ?_⟩
  intro X hX h k hh hk eh ek sizeH sizeK divH divK
  have t : max T₀ (max T₁ threshold) ≤ X := (le_max_right 1 _).trans hX
  have t₀ : T₀ ≤ X := (le_max_left _ _).trans t
  have t₁aux : max T₁ threshold ≤ X := (le_max_right T₀ _).trans t
  have t₁ : T₁ ≤ X := (le_max_left _ _).trans t₁aux
  have tThreshold : threshold ≤ X := (le_max_right _ _).trans t₁aux
  have X_ge_one : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (le_max_left 1 (max T₀ (max T₁ threshold))).trans hX
  have X_pos : (0 : ℝ) < (X : ℝ) := zero_lt_one.trans_le X_ge_one
  let paired := fun (n : ℕ) (a : ℤ) => (reps n h k).filter (fun p : ℕ =>
    Int.ModEq 3 (p : ℤ) a ∧ Int.ModEq 3 ((n - p : ℕ) : ℤ) k)
  let A := (Finset.Icc 4 X).filter (fun n : ℕ =>
    Even n ∧ (3 : ℤ) ∣ (n : ℤ) ∧ (paired n (-k)).card = 0)
  let B := (Finset.Icc 4 X).filter (fun n : ℕ =>
    Even n ∧ (3 : ℤ) ∣ (n : ℤ) + k ∧ (paired n k).card = 0)
  let E := (Finset.Icc 4 X).filter (fun n : ℕ =>
    Even n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - k ∧ (reps n h k).card = 0)
  change (E.card : ℝ) ≤ (X : ℝ) ^ (1 - d)
  have hA : (A.card : ℝ) ≤ (X : ℝ) ^ (1 - d₀) :=
    bound₀ X t₀ h k hh hk eh ek sizeH sizeK divH divK
  have hB : (B.card : ℝ) ≤ (X : ℝ) ^ (1 - d₁) :=
    bound₁ X t₁ h k hh hk eh ek sizeH sizeK divH divK
  have covered : E ⊆ A ∪ B := by
    intro n hn
    obtain ⟨inRange, evenN, diffN, emptyN⟩ := Finset.mem_filter.mp hn
    have restrictedEmpty (a : ℤ) : (paired n a).card = 0 := by
      rw [Finset.card_eq_zero] at emptyN
      simp [paired, emptyN]
    have residue : (3 : ℤ) ∣ (n : ℤ) ∨ (3 : ℤ) ∣ (n : ℤ) + k := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod] at diffN
      rw [Int.dvd_iff_emod_eq_zero] at divK
      simp only [Int.dvd_iff_emod_eq_zero]
      rw [Int.add_emod]
      have nCases : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1 ∨
          (n : ℤ) % 3 = 2 := by omega
      have kCases : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases nCases with nZero | nOne | nTwo
      · exact Or.inl nZero
      · rcases kCases with kOne | kTwo
        · exact (diffN (by rw [nOne, kOne] <;> decide)).elim
        · exact Or.inr (by rw [nOne, kTwo] <;> decide)
      · rcases kCases with kOne | kTwo
        · exact Or.inr (by rw [nTwo, kOne] <;> decide)
        · exact (diffN (by rw [nTwo, kTwo] <;> decide)).elim
    apply Finset.mem_union.mpr
    rcases residue with divisible | negative
    · exact Or.inl (Finset.mem_filter.mpr ⟨inRange, evenN, divisible, restrictedEmpty (-k)⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨inRange, evenN, negative, restrictedEmpty k⟩)
  have counted := (Finset.card_le_card covered).trans (Finset.card_union_le A B)
  have X_large : (2 : ℝ) ^ (1 / d) ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr tThreshold)
  have two_le_power : (2 : ℝ) ≤ (X : ℝ) ^ d := by
    have one : 1 / d * d = (1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hd)
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / d)) ^ d := by
        rw [← Real.rpow_mul (by norm_num), one, Real.rpow_one]
      _ ≤ (X : ℝ) ^ d := Real.rpow_le_rpow (by positivity) X_large hd.le
  calc
    (E.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast counted
    _ ≤ (X : ℝ) ^ (1 - d₀) + (X : ℝ) ^ (1 - d₁) := add_le_add hA hB
    _ ≤ (X : ℝ) ^ (1 - m) + (X : ℝ) ^ (1 - m) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le X_ge_one (sub_le_sub_left hm₀ 1))
      (Real.rpow_le_rpow_of_exponent_le X_ge_one (sub_le_sub_left hm₁ 1))
    _ = 2 * (X : ℝ) ^ (1 - m) := (two_mul _).symm
    _ ≤ (X : ℝ) ^ d * (X : ℝ) ^ (1 - m) :=
      mul_le_mul_of_nonneg_right two_le_power (by positivity)
    _ = (X : ℝ) ^ (1 - d) := by
      rw [← Real.rpow_add X_pos]
      congr 1
      dsimp only [d]
      ring
