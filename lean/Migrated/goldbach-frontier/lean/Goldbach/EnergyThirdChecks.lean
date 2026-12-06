import Goldbach.EnergyThird

/-!
# Checks on the energy statement

`energy 1 A = |A|`, `energy 2 A` is the usual count of quadruples `a + b = c + d`, and the case
`k = 1` of `goldbach_energy_third` gives `#sumFailures X ≤ X^(1/3+ε)` for large `X`.
-/

namespace Goldbach

open Finset

/-- `E_1(A) = |A|`. -/
theorem energy_one (A : Finset ℕ) : energy 1 A = A.card := by
  unfold energy
  have hdiag : ((Fintype.piFinset fun _ : Fin 1 => A) ×ˢ (Fintype.piFinset fun _ : Fin 1 => A)).filter
      (fun q => ∑ i, q.1 i = ∑ i, q.2 i) = (Fintype.piFinset fun _ : Fin 1 => A).diag := by
    ext q
    simp only [mem_filter, mem_product, mem_diag, Fin.sum_univ_one]
    constructor
    · rintro ⟨⟨h1, _⟩, h⟩
      refine ⟨h1, funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact h
    · rintro ⟨h1, h⟩
      exact ⟨⟨h1, h ▸ h1⟩, by rw [h]⟩
  rw [hdiag, diag_card, Fintype.card_piFinset_const, pow_one]

/-- `E_2(A) = #{(a, b, c, d) ∈ A⁴ : a + b = c + d}`. -/
theorem energy_two (A : Finset ℕ) :
    energy 2 A = ((A ×ˢ A ×ˢ A ×ˢ A).filter fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2).card := by
  unfold energy
  refine card_nbij' (fun q => (q.1 0, q.1 1, q.2 0, q.2 1))
    (fun r => (![r.1, r.2.1], ![r.2.2.1, r.2.2.2])) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, Fintype.mem_piFinset,
      Fin.sum_univ_two] at hq ⊢
    exact ⟨⟨hq.1.1 0, hq.1.1 1, hq.1.2 0, hq.1.2 1⟩, hq.2⟩
  · intro r hr
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, Fintype.mem_piFinset,
      Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hr ⊢
    exact ⟨⟨⟨hr.1.1, hr.1.2.1⟩, ⟨hr.1.2.2.1, hr.1.2.2.2⟩⟩, hr.2⟩
  · intro q _
    ext i <;> fin_cases i <;> rfl
  · intro r _
    rfl

/-- The case `k = 1`: for large `X`, `#sumFailures X ≤ X^(1/3+ε)`. -/
theorem goldbach_exceptional_third_of_energy (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ((sumFailures X).card : ℝ) ≤ (X : ℝ) ^ (1 / 3 + ε) := by
  obtain ⟨X₀, hX₀⟩ := goldbach_energy_third H 1 le_rfl ε hε
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := le_of_max_le_left hX
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have h := hX₀ X hX0 (sumFailures X) (Finset.Subset.refl _)
  rw [energy_one] at h
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hpos : 0 < (X : ℝ) ^ (1 / 3 + ε) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, ge_iff_le, div_le_iff₀ hpos] at h
  have hm : (0 : ℝ) ≤ ((sumFailures X).card : ℝ) := Nat.cast_nonneg _
  by_cases hm0 : ((sumFailures X).card : ℝ) = 0
  · rw [hm0]
    exact hpos.le
  · have hmpos : 0 < ((sumFailures X).card : ℝ) := lt_of_le_of_ne hm (Ne.symm hm0)
    have h2 : ((sumFailures X).card : ℝ) * ((sumFailures X).card : ℝ) ≤
        ((sumFailures X).card : ℝ) * (X : ℝ) ^ (1 / 3 + ε) := by
      simpa [pow_two] using h
    exact le_of_mul_le_mul_left h2 hmpos

end Goldbach
