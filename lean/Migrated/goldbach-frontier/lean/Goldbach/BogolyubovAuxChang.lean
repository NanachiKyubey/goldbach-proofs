import Goldbach.BogolyubovAuxBohr

/-! Chang's large-spectrum bound at threshold one half, via Mathlib's Riesz product. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical ComplexConjugate BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def charMean (T : Finset G) (χ : AddChar G ℂ) : ℂ := 𝔼 x ∈ T, χ x

noncomputable def spectrum (T : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter fun χ => 1 / 2 ≤ ‖charMean T χ‖

lemma charMean_norm (T : Finset G) (hT : T.Nonempty) (χ : AddChar G ℂ) :
    ‖charMean T χ‖ ≤ 1 := by
  simpa [charMean, hT] using (RCLike.norm_expect_le (K := ℂ) (s := T) (f := fun x => χ x))

private lemma exp_score {y : ℝ} (hy : |y| ≤ 1 / 16) :
    Real.exp (y - 1 / 128) ≤ 1 + y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hy
  have hpos : 0 < 1 + y := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [mul_nonneg (show 0 ≤ 1 / 16 + y by linarith)
    (show 0 ≤ 1 / 16 - y by linarith)]

lemma exp_expect_le {ι : Type*} (T : Finset ι) (hT : T.Nonempty) (f : ι → ℝ) :
    Real.exp (𝔼 x ∈ T, f x) ≤ 𝔼 x ∈ T, Real.exp (f x) := by
  let m := 𝔼 x ∈ T, f x
  have h := expect_le_expect (s := T) (fun x _ => Real.add_one_le_exp (f x - m))
  simp only [expect_add_distrib, expect_sub_distrib, expect_const hT, show (𝔼 x ∈ T, f x) = m from rfl,
    sub_self, zero_add] at h
  simp_rw [Real.exp_sub, ← expect_div] at h
  simpa [m] using (le_div_iff₀ (Real.exp_pos m)).mp h

omit [Fintype G] in
private lemma mean_re_mul (T : Finset G) (χ : AddChar G ℂ) (c : ℂ) :
    (𝔼 x ∈ T, (c * χ x).re) = (c * charMean T χ).re := by
  rw [charMean, mul_expect]
  simp only [expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum]

/-- A dissociated family in the half-spectrum has size at most `128 log(1/τ)`. -/
theorem dissociated_spectrum_card (T : Finset G) (hT : T.Nonempty)
    (F : Finset (AddChar G ℂ)) (hF : F ⊆ spectrum T) (hd : AddDissociated (F : Set (AddChar G ℂ))) :
    (F.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / T.card) := by
  classical
  let d (χ : AddChar G ℂ) : ℂ := if χ ∈ F then conj (charMean T χ) / 16 else 0
  let b (χ : AddChar G ℂ) (x : G) : ℝ := (d χ * χ x).re
  let score (x : G) : ℝ := ∑ χ ∈ F, (b χ x - 1 / 128)
  let P (x : G) : ℝ := ∏ χ ∈ F, (1 + b χ x)
  have hd' : AddDissociated {χ | d χ ≠ 0} := hd.subset (by
    intro χ hχ
    by_contra hn
    exact hχ (if_neg hn))
  have hP : (𝔼 x, P x) = 1 := by
    have hh := hd'.randomisation (fun _ => 1) d
    simp only [prod_const_one] at hh
    refine Eq.trans (expect_congr rfl (fun x _ => ?_)) hh
    exact prod_subset (subset_univ F) (fun χ _ hn => by simp [b, d, hn])
  have hsmall (χ : AddChar G ℂ) (hχ : χ ∈ F) (x : G) : |b χ x| ≤ 1 / 16 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [d, if_pos hχ, norm_mul, norm_div, RCLike.norm_conj, AddChar.norm_apply, mul_one]
    norm_num
    linarith [charMean_norm T hT χ]
  have point (x : G) : Real.exp (score x) ≤ P x := by
    rw [show score x = _ from rfl, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun χ hχ => exp_score (hsmall χ hχ x))
  have hsum : ∑ x ∈ T, Real.exp (score x) ≤ (Fintype.card G : ℝ) := calc
    _ ≤ ∑ x ∈ T, P x := sum_le_sum (fun x _ => point x)
    _ ≤ ∑ x, P x := sum_le_sum_of_subset_of_nonneg (subset_univ T)
      (fun x _ _ => (Real.exp_pos _).le.trans (point x))
    _ = _ := by rw [← Fintype.card_mul_expect, hP, mul_one]
  have hlarge (χ) (hχ : χ ∈ F) : 1 / 64 ≤ 𝔼 x ∈ T, b χ x := by
    have hχ' : (1 : ℝ) / 2 ≤ ‖charMean T χ‖ := (mem_filter.mp (hF hχ)).2
    dsimp only [b]
    rw [mean_re_mul, show d χ = _ from if_pos hχ, div_mul_eq_mul_div, Complex.conj_mul']
    norm_cast
    nlinarith [sq_nonneg (‖charMean T χ‖ - 1 / 2)]
  have hscore : (F.card : ℝ) / 128 ≤ 𝔼 x ∈ T, score x := by
    simp only [score, expect_sum_comm, expect_sub_distrib, expect_const hT]
    calc
      _ = ∑ _χ ∈ F, (1 / 128 : ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun χ hχ => by linarith [hlarge χ hχ]
  have htc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hgc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have H : Real.exp ((F.card : ℝ) / 128) ≤ (Fintype.card G : ℝ) / T.card :=
    (Real.exp_le_exp.mpr hscore).trans ((exp_expect_le T hT score).trans (by
    rw [expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hsum htc.le))
  have := (Real.le_log_iff_exp_le (div_pos hgc htc)).mpr H
  linarith

/-- Chang's lemma for the half-spectrum, in signed-span form. -/
theorem chang (T : Finset G) (hT : T.Nonempty) :
    ∃ F ⊆ spectrum T, (F.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / T.card) ∧
      spectrum T ⊆ F.addSpan := by
  classical
  let b := 128 * Real.log ((Fintype.card G : ℝ) / T.card)
  have hb : 0 ≤ b := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (one_le_div (by exact_mod_cast hT.card_pos : (0 : ℝ) < T.card)).2
    exact_mod_cast card_le_univ T
  obtain ⟨F, hF, hc, hspan⟩ := (spectrum T).exists_subset_addSpan_card_le_of_forall_addDissociated
    (d := ⌊b⌋₊) (fun F hf hd => Nat.le_floor (dissociated_spectrum_card T hT F hf hd))
  exact ⟨F, hF, (by exact_mod_cast hc : (F.card : ℝ) ≤ ⌊b⌋₊).trans (Nat.floor_le hb), hspan⟩

private lemma unit_prod_close {ι : Type*} (F : Finset ι) (z : ι → ℂ) {ρ : ℝ}
    (hz : ∀ i ∈ F, ‖z i‖ = 1) (h : ∀ i ∈ F, ‖z i - 1‖ ≤ ρ) :
    ‖(∏ i ∈ F, z i) - 1‖ ≤ F.card * ρ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have he (w : ℂ) : z a * w - 1 = z a * (w - 1) + (z a - 1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz a (by simp), one_mul]
    have hF := ih (fun i hi => hz i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi))
    linarith [h a (mem_insert_self ..)]

lemma bohr_addSpan (F : Finset (AddChar G ℂ)) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : G}
    (hx : InBohr F ρ x) : InBohr F.addSpan (F.card * ρ) x := by
  classical
  intro χ hχ
  obtain ⟨ε, hε, rfl⟩ := mem_addSpan.mp hχ
  rw [AddChar.sum_apply]
  simp only [AddChar.zsmul_apply]
  apply unit_prod_close
  · intro ψ _
    simp [norm_zpow]
  · intro ψ hψ
    rcases hε ψ with h | h | h
    · have hn : ψ x ≠ 0 := norm_ne_zero_iff.mp (by simp)
      rw [h, zpow_neg_one, show (ψ x)⁻¹ - 1 = (1 - ψ x) / ψ x by field_simp]
      simpa [norm_div, norm_sub_rev] using hx ψ hψ
    · simpa [h] using hρ
    · simpa [h] using hx ψ hψ

end Goldbach.Bogolyubov
