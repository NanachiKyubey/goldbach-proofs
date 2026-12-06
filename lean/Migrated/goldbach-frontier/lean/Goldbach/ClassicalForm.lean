import Goldbach.Defs

namespace Goldbach

open scoped Classical

noncomputable section

/-- Even `n ∈ [4, X]` that are not a sum of two primes. -/
def classicalFailures (X : ℕ) : Finset ℕ :=
  (Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)

/-- A dyadic exceptional-set bound transfers to the full initial interval at the same cutoff. -/
theorem classical_bound_of_dyadic_bound (t : ℝ) (ht : 0 ≤ t)
    (hdyadic : ∀ θ : ℝ, t < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    ∀ θ : ℝ, t < θ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((classicalFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  intro θ hθ
  obtain ⟨C, hC, hdyad⟩ := hdyadic θ hθ
  have hθpos : 0 < θ := ht.trans_lt hθ
  let r := (1 / 2 : ℝ) ^ θ
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hθpos
  have hden : 0 < 1 - r := sub_pos.mpr hr
  let D := C / (1 - r)
  have hD : 0 < D := div_pos hC hden
  have hDC : D * (1 - r) = C := div_mul_cancel₀ C (ne_of_gt hden)
  have hgeom : D * r + C = D := by linarith only [hDC]
  -- The shifted cutoff X - 1 decreases by a factor of at least 2 at each ceiling half.
  -- The inductive bound sums the resulting geometric series with ratio r.
  have hbound : ∀ X : ℕ, 1 ≤ X →
      ((classicalFailures X).card : ℝ) ≤ D * ((X : ℝ) - 1) ^ θ := by
    intro X
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      intro hX
      by_cases hsmall : X ≤ 4
      · have hempty : classicalFailures X = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro n hn
          obtain ⟨hnI, _, hnot⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
          have hn4 : n = 4 := by omega
          exact hnot ⟨2, 2, Nat.prime_two, Nat.prime_two, hn4.symm⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hD.le (Real.rpow_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hX)) _)
      · let Y := (X + 1) / 2
        have hY : 3 ≤ Y := by dsimp [Y]; omega
        have hYX : Y < X := by dsimp [Y]; omega
        have hX2Y : X ≤ 2 * Y := by dsimp [Y]; omega
        have h2YX : 2 * Y ≤ X + 1 := by dsimp [Y]; omega
        have hcover : classicalFailures X ⊆ classicalFailures Y ∪ sumFailures Y := by
          intro n hn
          obtain ⟨hnI, hnF⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hnI
          rcases le_total n Y with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnlo, h⟩, hnF⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h, hnhi.trans hX2Y⟩, hnF⟩)
        have hcard : ((classicalFailures X).card : ℝ) ≤
            ((classicalFailures Y).card : ℝ) + ((sumFailures Y).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        have hXbase : 0 ≤ (X : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hX)
        have hYbase : 0 ≤ (Y : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Y by omega))
        have hYhalf : (Y : ℝ) - 1 ≤ ((X : ℝ) - 1) * (1 / 2) := by
          have hcast : 2 * (Y : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h2YX
          linarith
        have hYle : (Y : ℝ) ≤ (X : ℝ) - 1 := by
          have hcast : (Y : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hYX)
          linarith
        have hhalf : ((Y : ℝ) - 1) ^ θ ≤ ((X : ℝ) - 1) ^ θ * r := by
          simpa only [r, Real.mul_rpow hXbase (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
            Real.rpow_le_rpow hYbase hYhalf hθpos.le
        calc
          ((classicalFailures X).card : ℝ) ≤ D * ((Y : ℝ) - 1) ^ θ + C * (Y : ℝ) ^ θ :=
            hcard.trans (add_le_add (ih Y hYX (by omega)) (hdyad Y hY))
          _ ≤ D * (((X : ℝ) - 1) ^ θ * r) + C * ((X : ℝ) - 1) ^ θ :=
            add_le_add (mul_le_mul_of_nonneg_left hhalf hD.le)
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg Y) hYle hθpos.le) hC.le)
          _ = (D * r + C) * ((X : ℝ) - 1) ^ θ := by ring
          _ = D * ((X : ℝ) - 1) ^ θ := by rw [hgeom]
  refine ⟨D, hD, fun X hX => (hbound X hX).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr (by exact_mod_cast hX)) (by linarith) hθpos.le) hD.le

end

end Goldbach
