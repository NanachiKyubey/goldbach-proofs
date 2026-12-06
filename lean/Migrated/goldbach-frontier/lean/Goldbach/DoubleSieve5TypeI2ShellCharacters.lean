import Goldbach.DoubleSieve5TypeI2ShellMoments

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

private theorem char_sum_units_zero {h : ℕ} [NeZero h]
    (χ : DirichletCharacter ℂ h) (hχ : χ ≠ 1) :
    (∑ a : (ZMod h)ˣ, χ (a : ZMod h)) = 0 := by
  have hex : ∃ u : (ZMod h)ˣ, χ (u : ZMod h) ≠ 1 := by
    by_contra! hh
    apply hχ
    ext z
    rw [MulChar.one_apply_coe, hh]
  obtain ⟨u, hu⟩ := hex
  apply eq_zero_of_mul_eq_self_left hu
  rw [mul_sum]
  simp only [← map_mul, ← Units.val_mul]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun a : (ZMod h)ˣ => χ (a : ZMod h))

private theorem gcoef_mul_right {h : ℕ} [NeZero h] (F : ZMod h → ℂ)
    (u : (ZMod h)ˣ) (χ : DirichletCharacter ℂ h) :
    gcoef (fun z => F (z * (u : ZMod h))) χ = χ (u : ZMod h) * gcoef F χ := by
  unfold gcoef
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ (fun a => ?_)
  have hu : χ (u : ZMod h) * χ (((a * u)⁻¹ : (ZMod h)ˣ) : ZMod h) =
      χ ((a⁻¹ : (ZMod h)ˣ) : ZMod h) := by
    rw [← map_mul, ← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, Units.val_mul]
  rw [← mul_assoc, hu]

private theorem gcoef_project {h : ℕ} [NeZero h] (F : ZMod h → ℂ)
    (χ : DirichletCharacter ℂ h) :
    gcoef (fun z => F z - unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h))) χ =
      if χ = 1 then 0 else gcoef F χ := by
  rw [show gcoef (fun z => F z - unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h))) χ =
    gcoef F χ - (∑ a : (ZMod h)ˣ, χ (↑(a⁻¹) : ZMod h)) * unitMean (fun a : (ZMod h)ˣ => F (a : ZMod h)) by
      simp only [gcoef, mul_sub, sum_sub_distrib, sum_mul]]
  by_cases hc : χ = 1
  · subst χ
    have hφ : (h.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos h)).ne'
    simp only [if_true, gcoef, MulChar.one_apply_coe, one_mul, sum_const, card_univ,
      nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient]
    change (∑ a : (ZMod h)ˣ, F a) - (h.totient : ℂ) * ((∑ a : (ZMod h)ˣ, F a) / (h.totient : ℂ)) = 0
    field_simp
    simp
  · have heq : (∑ a : (ZMod h)ˣ, χ (↑(a⁻¹) : ZMod h)) = ∑ a : (ZMod h)ˣ, χ (a : ZMod h) :=
      Equiv.sum_comp (Equiv.inv ((ZMod h)ˣ)) (fun a : (ZMod h)ˣ => χ (a : ZMod h))
    rw [if_neg hc, heq, char_sum_units_zero χ hc, zero_mul, sub_zero]

set_option maxHeartbeats 800000 in
/-- Multiplicative Parseval for the projected chart. The principal character
drops out before any bound on the twisted sums is applied. -/
theorem projected_character_identity {h : ℕ} [NeZero h] {ι : Type*}
    (I : Finset ι) (k : ι → (ZMod h)ˣ) (c : ι → ℂ) (F : ZMod h → ℂ) :
    (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖project (fun a =>
      ∑ j ∈ I, c j * F ((a : ZMod h) * (k j : ZMod h))) a‖ ^ 2 =
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ h)).erase 1,
          ‖gcoef F χ‖ ^ 2 * ‖∑ j ∈ I, c j * χ (k j : ZMod h)‖ ^ 2 := by
  let G (z : ZMod h) := ∑ j ∈ I, c j * F (z * (k j : ZMod h))
  have hg (χ : DirichletCharacter ℂ h) :
      gcoef G χ = gcoef F χ * ∑ j ∈ I, c j * χ (k j : ZMod h) := by
    calc
      _ = ∑ a : (ZMod h)ˣ, ∑ j ∈ I,
          c j * (χ (↑(a⁻¹) : ZMod h) * F ((a : ZMod h) * (k j : ZMod h))) := by
        unfold gcoef G
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ I, c j * gcoef (fun z => F (z * (k j : ZMod h))) χ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [gcoef, mul_sum]
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by rw [gcoef_mul_right]; ring
  change (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖G a - unitMean (fun z : (ZMod h)ˣ => G (z : ZMod h))‖ ^ 2 = _
  rw [← sum_norm_sq_gcoef (fun z => G z - unitMean (fun a : (ZMod h)ˣ => G (a : ZMod h)))]
  have heq (χ : DirichletCharacter ℂ h) :
      ‖gcoef (fun z => G z - unitMean (fun a : (ZMod h)ˣ => G (a : ZMod h))) χ‖ ^ 2 =
        if χ ≠ 1 then ‖gcoef F χ‖ ^ 2 * ‖∑ j ∈ I, c j * χ (k j : ZMod h)‖ ^ 2 else 0 := by
    rw [gcoef_project, hg]
    by_cases hχ : χ = 1 <;> simp [hχ, mul_pow]
  simp_rw [heq]
  rw [← sum_filter]
  congr 1
  ext χ
  simp

/-- A uniform local square bound for the nonprincipal twisted sums controls the
projected chart over the original full unit group. -/
theorem projected_character_arc_le {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    {ι : Type*} (I : Finset ι) (k : ι → (ZMod h)ˣ) (c : ι → ℝ → ℂ) (F : ZMod h → ℂ)
    (Δ M : ℝ) (hM : 0 ≤ M) (hc : ∀ i ∈ I, Continuous (c i))
    (hF : ∀ a : (ZMod h)ˣ, ‖F a‖ ≤ 1)
    (htwist : ∀ χ : DirichletCharacter ℂ h, χ ≠ 1 →
      (∫ β in Set.Icc (-Δ) Δ, ‖∑ i ∈ I, c i β * χ (k i : ZMod h)‖ ^ 2) ≤ M) :
    (∫ β in Set.Icc (-Δ) Δ, ∑ a : (ZMod q)ˣ, ‖project (fun v =>
      ∑ i ∈ I, c i β * F ((ZMod.unitsMap hh v : (ZMod h)ˣ) * (k i : ZMod h))) a‖ ^ 2) ≤
        (q.totient : ℝ) * M := by
  let R := Set.Icc (-Δ) Δ
  let Iχ := (univ : Finset (DirichletCharacter ℂ h)).erase 1
  let g (β : ℝ) (a : (ZMod h)ˣ) := ∑ i ∈ I, c i β * F ((a : ZMod h) * (k i : ZMod h))
  let v (χ : DirichletCharacter ℂ h) (β : ℝ) := ‖∑ i ∈ I, c i β * χ (k i : ZMod h)‖ ^ 2
  have hi (χ : DirichletCharacter ℂ h) : IntegrableOn (v χ) R :=
    ((continuous_finsetSum I (fun i hi => (hc i hi).mul continuous_const)).norm.pow 2).integrableOn_Icc
  have hφ : 0 < (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos h)
  have hnorm : (∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2) ≤ (h.totient : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ h, ‖gcoef F χ‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = (h.totient : ℝ) * ∑ z : (ZMod h)ˣ, ‖F z‖ ^ 2 := sum_norm_sq_gcoef F
      _ ≤ (h.totient : ℝ) * ∑ _z : (ZMod h)ˣ, (1 : ℝ) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hF z) 2) hφ.le
      _ = _ := by simp [nsmul_eq_mul, ZMod.card_units_eq_totient, pow_two]
  have hsum (β : ℝ) :
      (h.totient : ℝ) * ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2 =
        ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * v χ β := projected_character_identity I k (fun i => c i β) F
  have hlocal : (h.totient : ℝ) * (∫ β in R, ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2) ≤
      (h.totient : ℝ) ^ 2 * M := calc
    _ = ∫ β in R, ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * v χ β := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ ≤ ∑ χ ∈ Iχ, ‖gcoef F χ‖ ^ 2 * M := by
      rw [integral_finsetSum Iχ (fun χ _ => (hi χ).const_mul _)]
      refine sum_le_sum fun χ hχ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (htwist χ (mem_erase.mp hχ).1) (sq_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hnorm hM
  have hend : (∫ β in R, ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2) ≤ (h.totient : ℝ) * M := by
    apply (mul_le_mul_iff_right₀ hφ).mp
    simpa only [pow_two, mul_assoc] using hlocal
  have hlift (β : ℝ) :
      (∑ a : (ZMod q)ˣ, ‖project (fun v => g β (ZMod.unitsMap hh v)) a‖ ^ 2) =
        ((q.totient : ℝ) / h.totient) * ∑ a : (ZMod h)ˣ, ‖project (g β) a‖ ^ 2 := by
    simp_rw [project_unitsMap hh]
    rw [sum_pullback (ZMod.unitsMap hh) (ZMod.unitsMap_surjective hh)
      (fun a => ‖project (g β) a‖ ^ 2), ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  change (∫ β in R, ∑ a : (ZMod q)ˣ, ‖project (fun v => g β (ZMod.unitsMap hh v)) a‖ ^ 2) ≤ _
  simp_rw [hlift]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hend (by positivity)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hφ.ne']

end

end Goldbach.DoubleSieve5TypeI2Shell
