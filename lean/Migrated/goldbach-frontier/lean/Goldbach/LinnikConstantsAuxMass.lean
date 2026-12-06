import Goldbach.LinnikConstantsAuxEstimates
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A logarithmic bound on the sum of the positive squarefree weights. -/

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

private def correctionWeight (d : ℕ) : ℝ :=
  if eligible d then ∏ p ∈ d.primeFactors, (2 / ((p : ℝ) - 2)) else 0

private lemma correction_nonneg (d : ℕ) : 0 ≤ correctionWeight d := by
  unfold correctionWeight
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd h.1 hp
    positivity
  · exact le_rfl

private lemma hWeight_le_divisorSum (d : ℕ) :
    hWeight d ≤ (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) := by
  by_cases he : eligible d
  · apply le_of_eq
    have hc : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree he.2]
    unfold hWeight correctionWeight
    rw [if_pos he, ← sum_filter, sum_squarefree_divisors _ he.2.ne_zero]
    have hf : d.primeFactors.filter (2 < ·) = d.primeFactors :=
      filter_true_of_mem fun p hp => prime_gt_two_of_odd he.1 hp
    rw [hf, ← hc, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : (2 : ℝ) < p := by exact_mod_cast prime_gt_two_of_odd he.1 hp
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    <;> ring
  · rw [hWeight, if_neg he]
    exact div_nonneg (sum_nonneg fun a _ => correction_nonneg a) (Nat.cast_nonneg _)

private lemma sum_correction_le (t : ℕ) :
    (∑ d ∈ Icc 1 t, correctionWeight d / (d : ℝ)) ≤ Real.exp 1 := by
  let D := (Icc 1 t).filter eligible
  let S := (Icc 3 t).filter Nat.Prime
  let f : ℕ → ℝ := fun p => 2 / ((p : ℝ) * ((p : ℝ) - 2))
  have hmem (d : ℕ) (hd : d ∈ D) : d.primeFactors ∈ S.powerset := by
    obtain ⟨hdI, he⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime_gt_two_of_odd he.1 hp,
      (Nat.le_of_dvd (mem_Icc.mp hdI).1 (Nat.dvd_of_mem_primeFactors hp)).trans
        (mem_Icc.mp hdI).2⟩, Nat.prime_of_mem_primeFactors hp⟩
  have h_inj : Set.InjOn Nat.primeFactors D := by
    intro d hd e he hh
    change d ∈ D at hd
    change e ∈ D at he
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2,
      ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2.2, hh]
  have hp (p : ℕ) (hp : p ∈ S) : 2 < p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hf (p : ℕ) (h : p ∈ S) : 0 ≤ f p := by
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp p h
    dsimp [f]
    positivity
  calc
    _ = ∑ d ∈ D, ∏ p ∈ d.primeFactors, f p := by
      simp only [correctionWeight, ite_div, zero_div, ← sum_filter]
      apply sum_congr rfl
      intro d hd
      have hc : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.2]
      rw [← hc, ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp'
      have hpos : (2 : ℝ) < p := by
        exact_mod_cast prime_gt_two_of_odd (mem_filter.mp hd).2.1 hp'
      dsimp [f]
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
    _ = ∑ a ∈ D.image Nat.primeFactors, ∏ p ∈ a, f p :=
      (sum_image (f := fun a => ∏ p ∈ a, f p) h_inj).symm
    _ ≤ ∑ a ∈ S.powerset, ∏ p ∈ a, f p := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro a ha
        obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
        exact hmem d hd
      · exact fun a ha _ => prod_nonneg fun p hp' => hf p (mem_powerset.mp ha hp')
    _ = ∏ p ∈ S, (1 + f p) := (prod_one_add S).symm
    _ ≤ _ := by
      refine (prod_one_add_le_exp S f hf).trans (Real.exp_le_exp.mpr ?_)
      have hh := sum_odd_reciprocal_gap (s := S) fun p h =>
        ⟨((mem_filter.mp h).2).odd_iff.mpr (hp p h), hp p h⟩
      have he (p : ℕ) : f p = 2 * (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        dsimp [f]
        ring
      simp only [he, ← mul_sum]
      linarith

theorem hWeight_prefix_le (t : ℕ) :
    (∑ d ∈ Icc 1 t, hWeight d) ≤ Real.exp 1 * (1 + Real.log t) := by
  let I := Icc 1 t
  let A := I.sigma (fun d => d.divisorsAntidiagonal)
  let f : ℕ × ℕ → ℝ := fun x => correctionWeight x.1 / (x.1 : ℝ) * (x.2 : ℝ)⁻¹
  have hf (x : ℕ × ℕ) : 0 ≤ f x :=
    mul_nonneg (div_nonneg (correction_nonneg _) (Nat.cast_nonneg _)) (by positivity)
  have hpair (d : ℕ) :
      (∑ x ∈ d.divisorsAntidiagonal, f x) = (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) := by
    rw [Finset.sum_div, ← Nat.sum_divisorsAntidiagonal (fun a _ => correctionWeight a / (d : ℝ))]
    refine sum_congr rfl fun x hx => ?_
    have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have heR : (x.1 : ℝ) * (x.2 : ℝ) = (d : ℝ) := by exact_mod_cast he
    dsimp [f]
    rw [← heR, div_mul_eq_div_div, div_eq_mul_inv (correctionWeight x.1 / (x.1 : ℝ))]
  have h_inj : Set.InjOn (fun a : Σ _d : ℕ, ℕ × ℕ => a.2) A := by
    rintro ⟨d, x⟩ hd ⟨e, y⟩ he h
    change x = y at h
    subst y
    have hd' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hd).2).1
    have he' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp he).2).1
    have de : d = e := hd'.symm.trans he'
    subst e
    rfl
  have ha : A.image (fun a => a.2) ⊆ I ×ˢ I := by
    intro x hx
    obtain ⟨⟨d, x⟩, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdt, hx⟩ := mem_sigma.mp hd
    have hx0 := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx0.1,
      (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).trans (mem_Icc.mp hdt).2⟩,
      mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx0.2,
        (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans (mem_Icc.mp hdt).2⟩⟩
  calc
    _ ≤ ∑ d ∈ I, (∑ a ∈ d.divisors, correctionWeight a) / (d : ℝ) :=
      sum_le_sum fun d _ => hWeight_le_divisorSum d
    _ = ∑ y ∈ A, f y.2 := by
      rw [Finset.sum_sigma]
      exact sum_congr rfl fun d _ => (hpair d).symm
    _ = ∑ x ∈ A.image (fun a => a.2), f x := (sum_image h_inj).symm
    _ ≤ ∑ x ∈ I ×ˢ I, f x := sum_le_sum_of_subset_of_nonneg ha fun x _ _ => hf x
    _ = (∑ a ∈ I, correctionWeight a / (a : ℝ)) * (∑ b ∈ I, (b : ℝ)⁻¹) := by
      rw [Finset.sum_product, sum_mul]
      simp only [f, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul (sum_correction_le t) _ (sum_nonneg fun b _ => by positivity)
        (Real.exp_nonneg _)
      simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log t

end
end Goldbach.Linnik
