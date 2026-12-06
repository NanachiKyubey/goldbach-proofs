import Goldbach.DoubleSieve5Defs
import Goldbach.MajorArcGRHAux
import Mathlib.Data.ZMod.Units

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

theorem sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ j ∈ s, f j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
  simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_card_mul_sum_sq s _)

theorem norm_sum_fourth_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ j ∈ s, f j‖ ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ j ∈ s, ‖f j‖ ^ 4 := by
  calc
    _ = (‖∑ j ∈ s, f j‖ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (norm_sum_sq_le s f) 2
    _ = (s.card : ℝ) ^ 2 * (∑ j ∈ s, ‖f j‖ ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * (∑ j ∈ s, (‖f j‖ ^ 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_sq_le_card_mul_sum_sq s _) (sq_nonneg _)
    _ = _ := by simp_rw [← pow_mul, show (2 * 2 : ℕ) = 4 by decide]; ring

theorem norm_sub_fourth_le (u v : ℂ) : ‖u - v‖ ^ 4 ≤ 8 * (‖u‖ ^ 4 + ‖v‖ ^ 4) := by
  have h := norm_sub_le u v
  have hsq : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖u‖ - ‖v‖)]
  calc
    _ ≤ (‖u‖ + ‖v‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h 4
    _ = ((‖u‖ + ‖v‖) ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

abbrev unitMean {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) : ℂ :=
  (∑ a : (ZMod q)ˣ, f a) / (Nat.totient q : ℂ)

theorem project_sum {q : ℕ} [NeZero q] {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => ∑ j ∈ s, f j v) a = ∑ j ∈ s, project (f j) a := by
  simp only [project, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset (ZMod q)ˣ)), sum_div]

theorem project_sub {q : ℕ} [NeZero q] (f g : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => f v - g v) a = project f a - project g a := by
  simp only [project, sum_sub_distrib, sub_div]
  ring

theorem project_smul {q : ℕ} [NeZero q] (c : ℂ) (f : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => c * f v) a = c * project f a := by
  simp only [project, ← mul_sum, mul_div_assoc, mul_sub]

theorem project_fourth_le {q : ℕ} [NeZero q] (f : (ZMod q)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖project f a‖ ^ 4) ≤ 16 * ∑ a : (ZMod q)ˣ, ‖f a‖ ^ 4 := by
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hmean : (q.totient : ℝ) * ‖unitMean f‖ ^ 4 ≤ ∑ a : (ZMod q)ˣ, ‖f a‖ ^ 4 := by
    have H := norm_sum_fourth_le univ f
    rw [card_univ, ZMod.card_units_eq_totient] at H
    rw [unitMean, norm_div, Complex.norm_natCast, div_pow, ← mul_div_assoc,
      div_le_iff₀ (pow_pos hφ 4)]
    have H' := mul_le_mul_of_nonneg_left H hφ.le
    simpa only [pow_succ _ 3, mul_assoc, mul_comm, mul_left_comm] using H'
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, 8 * (‖f a‖ ^ 4 + ‖unitMean f‖ ^ 4) :=
      sum_le_sum fun a _ => norm_sub_fourth_le (f a) (unitMean f)
    _ = 8 * ((∑ a : (ZMod q)ˣ, ‖f a‖ ^ 4) + (q.totient : ℝ) * ‖unitMean f‖ ^ 4) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ZMod.card_units_eq_totient]
    _ ≤ _ := by linarith only [hmean]

/-- A surjective homomorphism lifts the sum of any function with a uniform fiber size. -/
theorem sum_pullback {G H 𝕜 : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [Field 𝕜] [CharZero 𝕜] (f : G →* H) (hf : Function.Surjective f) (F : H → 𝕜) :
    (∑ x : G, F (f x)) = (Fintype.card G : 𝕜) / (Fintype.card H : 𝕜) * ∑ y : H, F y := by
  have hH : (Fintype.card H : 𝕜) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := H)).ne'
  have hleft (y : H) : (∑ x : G, F (y * f x)) = ∑ x : G, F (f x) := by
    obtain ⟨x₀, rfl⟩ := hf y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x₀) (fun x => F (f x))
  have hright (x : G) : (∑ y : H, F (y * f x)) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight (f x)) F
  have hcard : (Fintype.card H : 𝕜) * (∑ x : G, F (f x)) =
      (Fintype.card G : 𝕜) * ∑ y : H, F y := calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp [hleft, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by simp [hright, nsmul_eq_mul]
  apply (mul_left_cancel₀ hH)
  calc
    _ = (Fintype.card G : 𝕜) * ∑ y : H, F y := hcard
    _ = _ := by field_simp

theorem project_unitsMap {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (f : (ZMod h)ˣ → ℂ) (a : (ZMod q)ˣ) :
    project (fun v => f (ZMod.unitsMap hh v)) a = project f (ZMod.unitsMap hh a) := by
  have hq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hs := sum_pullback (ZMod.unitsMap hh) (ZMod.unitsMap_surjective hh) f
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at hs
  rw [project, project, hs]
  congr 1
  field_simp

/-- Center over all lifted units, then take the fourth moment over that same group. -/
theorem project_fourth_unitsMap {q h : ℕ} [NeZero q] [NeZero h] (hh : h ∣ q)
    (f : (ZMod h)ˣ → ℂ) :
    (∑ a : (ZMod q)ˣ, ‖project (fun v => f (ZMod.unitsMap hh v)) a‖ ^ 4) ≤
      16 * ((q.totient : ℝ) / h.totient) * (∑ a : (ZMod h)ˣ, ‖f a‖ ^ 4) := by
  simp_rw [project_unitsMap hh]
  rw [sum_pullback (ZMod.unitsMap hh) (ZMod.unitsMap_surjective hh)
    (fun a => ‖project f a‖ ^ 4), ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
  have H := mul_le_mul_of_nonneg_left (project_fourth_le f)
    (by positivity : 0 ≤ (q.totient : ℝ) / h.totient)
  simpa only [mul_assoc, mul_left_comm] using H

end

end Goldbach.DoubleSieve5TypeI2Shell
