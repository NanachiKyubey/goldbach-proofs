import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

-- child 1 en: Power saving for Goldbach exceptions on the right half among multiples of four.
-- child 1 zh: 窗口右半段的哥德巴赫例外中，四的倍数满足幂次节省。
-- child 2 en: Power saving for Goldbach exceptions on the right half in the residue two modulo four.
-- child 2 zh: 窗口右半段的哥德巴赫例外中，模四余二的数满足幂次节省。

theorem Conjectures.Cuts.Cut68d5c0d852b0c353c4b6e8a4
    (h0 : ∀ ε : ℝ, 0 < ε →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + ε) < (H : ℝ) →
        ((Set.ofPred (fun n : ℕ => n ∈ Set.Icc (X - H / 2 + 1) X ∧
        4 ≤ n ∧ Nat.mod n (4 : ℕ) = 0 ∧
        ∀ p : ℕ, p ≤ n → ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).ncard : ℝ) ≤
          C * (H : ℝ) ^ (1 - δ))
    (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ ((7 / 120 : ℝ) + ε) < (H : ℝ) →
        ((Set.ofPred (fun n : ℕ => n ∈ Set.Icc (X - H / 2 + 1) X ∧
        4 ≤ n ∧ Nat.mod n (4 : ℕ) = 2 ∧
        ∀ p : ℕ, p ≤ n → ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).ncard : ℝ) ≤
          C * (H : ℝ) ^ (1 - δ)) : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7 / (2 : ℕ) + (1 : ℕ)) x6 | (4 : ℕ) ≤ x11 ∧ Even x11 ∧ ∀ x12 ∈ Finset.range (x11 + (1 : ℕ)), ¬(Nat.Prime x12 ∧ Nat.Prime (x11 - x12))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro ε hε
  obtain ⟨δ0, C0, hδ0, hδ0lt, hC0, T0, h0⟩ := h0 ε hε
  obtain ⟨δ2, C2, hδ2, hδ2lt, hC2, T2, h2⟩ := h2 ε hε
  refine ⟨min δ0 δ2, C0 + C2, lt_min hδ0 hδ2, (min_le_left ..).trans_lt hδ0lt,
    (add_pos hC0 hC2), max T0 T2, ?_⟩
  intro X H hT hHX hScale
  have hH : (1 : ℝ) ≤ (H : ℝ) := by
    have hPos : (0 : ℝ) < (H : ℝ) :=
      (Real.rpow_nonneg (Nat.cast_nonneg X) _).trans_lt hScale
    have hPosNat : 0 < H := by exact_mod_cast hPos
    exact_mod_cast hPosNat
  let absent (n : ℕ) := ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))
  let window := (Finset.Icc (X - H / 2 + 1) X).filter (fun n => 4 ≤ n ∧ Even n ∧ absent n)
  let shell (a : ℕ) :=
    (Finset.Icc (X - H / 2 + 1) X).filter (fun n => 4 ≤ n ∧ Nat.mod n 4 = a ∧ absent n)
  change (window.card : ℝ) ≤ _
  have cover : window ⊆ shell 0 ∪ shell 2 := by
    intro n hn
    obtain ⟨hI, hn4, hEven, hAbs⟩ := Finset.mem_filter.mp hn
    have hSplit : Nat.mod n 4 = 0 ∨ Nat.mod n 4 = 2 := by
      have hEvenMod : Nat.mod n 2 = 0 := Nat.even_iff.mp hEven
      have hMod : Nat.mod (Nat.mod n 4) 2 = 0 :=
        (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)).trans hEvenMod
      have hLt : Nat.mod n 4 < 4 := Nat.mod_lt n (by decide)
      generalize Nat.mod n 4 = m at hLt hMod ⊢
      interval_cases m <;> simp_all
    apply Finset.mem_union.mpr
    rcases hSplit with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hI, hn4, h, hAbs⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hI, hn4, h, hAbs⟩)
  have shellCard (a : ℕ) : (shell a).card =
      (Set.ofPred (fun n : ℕ => n ∈ Set.Icc (X - H / 2 + 1) X ∧
        4 ≤ n ∧ Nat.mod n (4 : ℕ) = a ∧
        ∀ p : ℕ, p ≤ n → ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).ncard := by
    rw [← Set.ncard_coe_finset]
    apply congrArg Set.ncard
    ext n
    simp only [Finset.mem_coe, shell, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq,
      Set.mem_Icc, absent, Finset.mem_range, Nat.lt_succ_iff]
  have hCard := (Finset.card_le_card cover).trans (Finset.card_union_le (shell 0) (shell 2))
  have pow0 := Real.rpow_le_rpow_of_exponent_le hH
    (sub_le_sub_left (min_le_left δ0 δ2) 1)
  have pow2 := Real.rpow_le_rpow_of_exponent_le hH
    (sub_le_sub_left (min_le_right δ0 δ2) 1)
  calc
    (window.card : ℝ) ≤ (shell 0).card + (shell 2).card := by exact_mod_cast hCard
    _ ≤ C0 * (H : ℝ) ^ (1 - δ0) + C2 * (H : ℝ) ^ (1 - δ2) := by
      rw [shellCard 0, shellCard 2]
      exact add_le_add (h0 X H ((le_max_left ..).trans hT) hHX hScale)
        (h2 X H ((le_max_right ..).trans hT) hHX hScale)
    _ ≤ C0 * (H : ℝ) ^ (1 - min δ0 δ2) + C2 * (H : ℝ) ^ (1 - min δ0 δ2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left pow0 hC0.le)
        (mul_le_mul_of_nonneg_left pow2 hC2.le)
    _ = (C0 + C2) * (H : ℝ) ^ (1 - min δ0 δ2) := (add_mul ..).symm
