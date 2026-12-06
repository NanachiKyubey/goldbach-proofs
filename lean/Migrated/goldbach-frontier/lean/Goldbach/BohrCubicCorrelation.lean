import Goldbach.BohrCubicSampling
import Goldbach.BogolyubovAuxFourier

/-! The normalized autocorrelation of a nearly invariant level set has Fourier
mass one. Six smoothing steps suffice at every density. -/

namespace Goldbach.BohrCubic

open Finset Bogolyubov
open scoped Classical Pointwise BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Counting measure on the full group is translation invariant. -/
theorem sum_translate (f : G → ℝ) (t : G) : ∑ x, f (x+t) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

private theorem indicator_coeff (V : Finset G) (hV : V.Nonempty) (χ : AddChar G ℂ) :
    Bogolyubov.fourierCoeff (fun y => (bit (y ∈ V) : ℂ)) χ =
      (V.card : ℂ) / (Fintype.card G : ℂ) * conj (charMean V χ) := by
  have hV' : (V.card : ℂ) ≠ 0 := by exact_mod_cast hV.card_ne_zero
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ y : G, (bit (y ∈ V) : ℂ) * χ (-y)) = ∑ y ∈ V, χ (-y) := by
    calc
      _ = ∑ y : G, if y ∈ V then χ (-y) else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ V <;> simp [bit, hy]
      _ = _ := by rw [← sum_filter]; simp
  rw [Bogolyubov.fourierCoeff, expect_eq_sum_div_card, hsum, charMean, expect_eq_sum_div_card]
  simp only [map_div₀, map_sum, map_natCast, card_univ, AddChar.map_neg_eq_inv,
    fun y => Complex.inv_eq_conj (χ.norm_apply y)]
  field_simp

/-- Chang compression and six-fold smoothing of the autocorrelation. The
hypothesis is the cardinality of the symmetric difference with the translate. -/
theorem autocorrelation_bohr (V T : Finset G) (hV : V.Nonempty) (hT : T.Nonempty)
    (hp : ∀ t ∈ T, ∑ x : G, |bit (x+t ∈ V) - bit (x ∈ V)| ≤ (V.card : ℝ) / 32) :
    ∃ F : Finset (AddChar G ℂ),
      (F.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / T.card) ∧
      ∀ x, InBohr F (1 / (10 * (F.card + 1 : ℝ))) x → x ∈ V - V := by
  classical
  let φ (x : G) : ℂ := (bit (x ∈ V) : ℝ)
  let g := smooth V φ 1
  let c (χ : AddChar G ℂ) := Bogolyubov.fourierCoeff φ χ * charMean V χ
  have hexp (x : G) : ∑ χ, c χ * χ x = g x := by
    simpa [c, g, pow_one] using (smooth_expansion V φ _ (fourier_expansion φ) 1 x).symm
  have hVc : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hNc : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hc (χ : AddChar G ℂ) : ‖c χ‖ =
      ((V.card : ℝ) / (Fintype.card G : ℝ)) * ‖charMean V χ‖ ^ 2 := by
    dsimp only [c, φ]
    rw [indicator_coeff V hV, norm_mul, norm_mul, norm_div]
    simp [pow_two, mul_assoc]
  have hmass : ∑ χ, ‖c χ‖ = 1 := by
    simp only [hc, ← mul_sum, charMean_parseval V hV]
    field_simp
  have hperiod (t) (ht : t ∈ T) (x : G) : ‖g (x+t) - g x‖ ≤ 1/32 := by
    change ‖(𝔼 y ∈ V, φ (x+t+y)) - (𝔼 y ∈ V, φ (x+y))‖ ≤ _
    rw [← expect_sub_distrib]
    refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
    simp only [φ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, expect_eq_sum_div_card]
    rw [div_le_iff₀ hVc]
    let d (y : G) := |bit (y+t ∈ V) - bit (y ∈ V)|
    have h₁ : ∑ y ∈ V, d (y+x) ≤ ∑ y : G, d (y+x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => abs_nonneg _)
    rw [sum_translate d x] at h₁
    simpa only [d, add_comm, add_left_comm, add_assoc, div_eq_mul_inv, one_mul, mul_comm] using
      h₁.trans (hp _ ht)
  have h₀ : g 0 = 1 := by
    change (𝔼 y ∈ V, φ (0+y)) = 1
    rw [← expect_const hV (1 : ℂ)]
    exact expect_congr rfl (fun y hy => by simp [φ, bit, hy])
  obtain ⟨F, _, hF, hspan⟩ := chang T hT
  refine ⟨F, hF, fun x hx => ?_⟩
  have hspec : InBohr (spectrum T) (1/10) x := by
    intro χ hχ
    refine (bohr_addSpan F (by positivity) hx χ (hspan hχ)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hvar := smooth_bohr T hT g c hexp 6 (by norm_num) hspec
  rw [hmass, mul_one] at hvar
  by_contra hx'
  have hz : g x = 0 := by
    apply expect_eq_zero
    intro y hy
    have hxy : x+y ∉ V := fun hh => hx' (by simpa using sub_mem_sub hh hy)
    simp [smooth, φ, bit, hxy]
  have H := dist_triangle (g x) (smooth T g 6 x) (g 0)
  have H' := dist_triangle (smooth T g 6 x) (smooth T g 6 0) (g 0)
  rw [dist_comm (g x) (smooth T g 6 x)] at H
  simp only [dist_eq_norm] at H H'
  have hdist : ‖g x - g 0‖ = 1 := by simp [hz, h₀]
  linarith only [hvar, H, H', hdist, smooth_close T hT g hperiod 6 x, smooth_close T hT g hperiod 6 0]

end Goldbach.BohrCubic
