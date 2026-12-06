import Goldbach.PowerSavingDefs

/-! The progression saving throughout Appendix A's open exponent range. -/

namespace Goldbach

/-- Apply the target exclusion at the progression slack and absorb the finite initial range. -/
theorem ps_progression_range_of (hNoSubset : ps_no_subset) : ps_progression_range := by
  intro c hc hcUpper hGRH
  have hcSixth : c < 1 / 6 := by linarith only [hcUpper]
  have hRange : 0 < rangeGap c := by
    unfold rangeGap
    linarith only [hcSixth]
  have hProgression : 0 < progressionGap c := by
    unfold progressionGap
    linarith only [hcUpper]
  have hSlack : 0 < progressionSlack c := by
    unfold progressionSlack
    exact div_pos (lt_min hRange hProgression) (by norm_num)
  have hRangeBudget : 20 * progressionSlack c ≤ rangeGap c := by
    unfold progressionSlack
    linarith only [min_le_left (rangeGap c) (progressionGap c)]
  let p : PSExponents := ⟨c, progressionSlack c, hc, hcSixth, hSlack, hRangeBudget⟩
  have hMargin : p.c + 130 * ξ p < r p / 2 := by
    have hProgressionBudget : 20 * progressionSlack c ≤ progressionGap c := by
      unfold progressionSlack
      linarith only [min_le_right (rangeGap c) (progressionGap c)]
    change c + 130 * (progressionSlack c / 10000) <
      (1 / 2 - c - 2 * progressionSlack c) / 2 / 2
    unfold progressionGap at hProgressionBudget
    linarith only [hSlack, hProgressionBudget]
  obtain ⟨X₁, _, hExclude⟩ := hNoSubset hGRH p hMargin
  have hConstant : 1 ≤ (X₁ : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) X₁]
  refine ⟨(X₁ : ℝ) + 1, zero_lt_one.trans_le hConstant, ?_⟩
  intro X hX
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hPower : 1 ≤ (X : ℝ) ^ (1 / 2 - c) := Real.one_le_rpow hx (by linarith only [hcUpper])
  by_cases hLarge : X₁ ≤ X
  · have hCard : (sumFailures X).card < ⌈(X : ℝ) ^ (1 / 2 - c)⌉₊ := by
      by_contra! hGe
      obtain ⟨A, hA, hACard⟩ := Finset.exists_subset_card_eq hGe
      exact hExclude X hLarge A ⟨hA, hACard⟩
    have hBound : ((sumFailures X).card : ℝ) < (X : ℝ) ^ (1 / 2 - c) := Nat.lt_ceil.mp hCard
    exact hBound.le.trans (le_mul_of_one_le_left (zero_le_one.trans hPower) hConstant)
  · calc
      _ ≤ (X : ℝ) + 1 := Exc.card_sumFailures_le X
      _ ≤ (X₁ : ℝ) + 1 := by
        have hSmall : (X : ℝ) ≤ (X₁ : ℝ) := Nat.cast_le.mpr (lt_of_not_ge hLarge).le
        linarith only [hSmall]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPower

end Goldbach
