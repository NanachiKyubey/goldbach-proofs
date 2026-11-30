import Mathlib

-- child 1 zh: 两个移位均为 3 的倍数时，对所有偶数目标证明移位陈氏例外集的统一幂节省。
-- child 1 en: With both shifts divisible by 3, prove a uniform power saving for exceptions among all even targets.
-- child 2 zh: 只需让第一个移位能被 3 整除。对目标与第二个移位模 3 不同的偶数证明统一幂节省。
-- child 2 en: With only the first shift divisible by 3, prove a uniform power saving among even targets incongruent to the second shift modulo 3.
-- child 3 zh: 两个移位均不能被 3 整除时，对与两移位之和模 3 同余的偶数证明统一幂节省。
-- child 3 en: With neither shift divisible by 3, prove a uniform power saving among even targets congruent to the sum of the shifts modulo 3.

theorem Conjectures.Cuts.Cut4e6103ab5b9c225c2ba3073e
    (bothMultiples :
      let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n => Even n ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ))
    (leftMultiple :
      let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - k ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ))
    (neitherMultiple :
      let reps := fun (n : ℕ) (h k : ℤ) => (Finset.range (n + 1)).filter (fun p =>
        p.Prime ∧ (n - p).Prime ∧ 1 < (p : ℤ) + h ∧ 1 < ((n - p : ℕ) : ℤ) + k ∧
        ((p : ℤ) + h).toNat.primeFactorsList.length ≤ 2 ∧
        (((n - p : ℕ) : ℤ) + k).toNat.primeFactorsList.length ≤ 2)
      ∀ H : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
        ∀ h k : ℤ, h ≠ 0 → k ≠ 0 → Even h → Even k →
          (h.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          (k.natAbs : ℝ) ≤ Real.log (X : ℝ) ^ H →
          ¬ (3 : ℤ) ∣ h → ¬ (3 : ℤ) ∣ k →
          let bad : ℕ → Prop := fun n =>
            Even n ∧ (3 : ℤ) ∣ (n : ℤ) - h - k ∧ (reps n h k).card = 0
          (((Finset.Icc 4 X).filter bad).card : ℝ) ≤ (X : ℝ) ^ (1 - δ)) :
    (let x1 : ℕ → ℤ → ℤ → Prop := fun (x1 : ℕ) (x2 x3 : ℤ) => (3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∨ (3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x3 ∨ ¬(3 : ℤ) ∣ x2 ∧ (3 : ℤ) ∣ x3 ∧ ¬(3 : ℤ) ∣ (↑x1 : ℤ) - x2 ∨ ¬(3 : ℤ) ∣ x2 ∧ ¬(3 : ℤ) ∣ x3 ∧ (3 : ℤ) ∣ (↑x1 : ℤ) - x2 - x3; have x2 : ℕ → ℤ → ℤ → Finset ℕ := fun (x2 : ℕ) (x3 x4 : ℤ) => {x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ Nat.Prime (x2 - x5) ∧ (1 : ℤ) < (↑x5 : ℤ) + x3 ∧ (1 : ℤ) < (↑(x2 - x5) : ℤ) + x4 ∧ ((↑x5 : ℤ) + x3).toNat.primeFactorsList.length ≤ (2 : ℕ) ∧ ((↑(x2 - x5) : ℤ) + x4).toNat.primeFactorsList.length ≤ (2 : ℕ)}; ∀ (x3 : ℕ),   ∃ (x4 : ℝ),     (0 : ℝ) < x4 ∧       x4 < (1 : ℝ) ∧         ∃ (x5 : ℕ),           ∀ (x6 : ℕ),             x5 ≤ x6 →               ∀ (x8 x9 : ℤ),                 x8 ≠ (0 : ℤ) →                   x9 ≠ (0 : ℤ) →                     Even x8 →                       Even x9 →                         (↑x8.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                           (↑x9.natAbs : ℝ) ≤ Real.log (↑x6 : ℝ) ^ x3 →                             let x16 : ℕ → Prop := fun (x16 : ℕ) => Even x16 ∧ x1 x16 x8 x9 ∧ (x2 x16 x8 x9).card = (0 : ℕ);                             (↑(Finset.filter x16 (Finset.Icc (4 : ℕ) x6)).card : ℝ) ≤ (↑x6 : ℝ) ^ ((1 : ℝ) - x4)) := by
  intro ok reps H
  obtain ⟨d₀, hd₀, hd₀one, T₀, b₀⟩ := bothMultiples H
  obtain ⟨d₁, hd₁, hd₁one, T₁, b₁⟩ := leftMultiple H
  obtain ⟨d₂, hd₂, hd₂one, T₂, b₂⟩ := neitherMultiple H
  let d := min d₀ (min d₁ d₂)
  have d_le₀ : d ≤ d₀ := min_le_left _ _
  have d_le₁ : d ≤ d₁ := (min_le_right d₀ _).trans (min_le_left _ _)
  have d_le₂ : d ≤ d₂ := (min_le_right d₀ _).trans (min_le_right _ _)
  refine ⟨d, lt_min hd₀ (lt_min hd₁ hd₂), d_le₀.trans_lt hd₀one,
    max 1 (max T₀ (max T₁ T₂)), ?_⟩
  intro X hX h k hh hk eh ek sizeH sizeK
  change ((Finset.Icc 4 X).filter (fun n =>
    Even n ∧ ok n h k ∧ (reps n h k).card = 0)).card ≤ (X : ℝ) ^ (1 - d)
  have X_ge_one : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (le_max_left 1 (max T₀ (max T₁ T₂))).trans hX
  have thresholds : max T₀ (max T₁ T₂) ≤ X := (le_max_right 1 _).trans hX
  have t₀ : T₀ ≤ X := (le_max_left _ _).trans thresholds
  have t₁₂ : max T₁ T₂ ≤ X := (le_max_right T₀ _).trans thresholds
  have t₁ : T₁ ≤ X := (le_max_left _ _).trans t₁₂
  have t₂ : T₂ ≤ X := (le_max_right _ _).trans t₁₂
  have transfer {δ : ℝ} (d_le : d ≤ δ) (target : ℕ → Prop) [DecidablePred target]
      (covered : ∀ n, Even n ∧ ok n h k ∧ (reps n h k).card = 0 → target n)
      (bound : ((Finset.Icc 4 X).filter target).card ≤ (X : ℝ) ^ (1 - δ)) :
      ((Finset.Icc 4 X).filter (fun n =>
        Even n ∧ ok n h k ∧ (reps n h k).card = 0)).card ≤ (X : ℝ) ^ (1 - d) := by
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans
      (bound.trans (Real.rpow_le_rpow_of_exponent_le X_ge_one (sub_le_sub_left d_le 1)))
    intro n hn
    obtain ⟨hnRange, hnBad⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnRange, covered n hnBad⟩
  have swapEmpty (n : ℕ) (empty : (reps n h k).card = 0) : (reps n k h).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at empty ⊢
    intro p hp
    have other : n - p ∈ reps n h k := by
      dsimp only [reps] at hp ⊢
      rcases Finset.mem_filter.mp hp with ⟨inside, pPrime, qPrime, pShift, qShift, pFactors, qFactors⟩
      have p_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp inside)
      have back : n - (n - p) = p := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), ?_⟩
      rw [back]
      exact ⟨qPrime, pPrime, qShift, pShift, qFactors, pFactors⟩
    exact empty (n - p) other
  by_cases hDiv : (3 : ℤ) ∣ h
  · by_cases kDiv : (3 : ℤ) ∣ k
    · refine transfer d_le₀ (fun n => Even n ∧ (reps n h k).card = 0) ?_
        (b₀ X t₀ h k hh hk eh ek sizeH sizeK hDiv kDiv)
      exact fun _ hn => ⟨hn.1, hn.2.2⟩
    · refine transfer d_le₁
        (fun n => Even n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - k ∧ (reps n h k).card = 0) ?_
        (b₁ X t₁ h k hh hk eh ek sizeH sizeK hDiv kDiv)
      intro n hn
      exact ⟨hn.1, by simpa [ok, hDiv, kDiv] using hn.2.1, hn.2.2⟩
  · by_cases kDiv : (3 : ℤ) ∣ k
    · refine transfer d_le₁
        (fun n => Even n ∧ ¬ (3 : ℤ) ∣ (n : ℤ) - h ∧ (reps n k h).card = 0) ?_
        (b₁ X t₁ k h hk hh ek eh sizeK sizeH kDiv hDiv)
      intro n hn
      exact ⟨hn.1, by simpa [ok, hDiv, kDiv] using hn.2.1, swapEmpty n hn.2.2⟩
    · refine transfer d_le₂
        (fun n => Even n ∧ (3 : ℤ) ∣ (n : ℤ) - h - k ∧ (reps n h k).card = 0) ?_
        (b₂ X t₂ h k hh hk eh ek sizeH sizeK hDiv kDiv)
      intro n hn
      exact ⟨hn.1, by simpa [ok, hDiv, kDiv] using hn.2.1, hn.2.2⟩
