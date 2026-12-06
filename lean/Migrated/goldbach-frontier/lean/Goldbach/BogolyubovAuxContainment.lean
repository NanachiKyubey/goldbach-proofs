import Goldbach.BogolyubovAuxSampling
import Goldbach.BogolyubovAuxFourier

/-! From uniform almost-periodicity and Fourier smoothing to a Bohr set in `2A-2A`. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped Classical Pointwise BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def sumIndicator (A : Finset G) (x : G) : ℝ := if x ∈ A + A then 1 else 0

omit [Fintype G] in
lemma sumIndicator_bounds (A : Finset G) (x : G) :
    0 ≤ sumIndicator A x ∧ sumIndicator A x ≤ 1 := by
  unfold sumIndicator
  split <;> norm_num

omit [Fintype G] in
private lemma average_at_zero (A : Finset G) (hA : A.Nonempty) :
    averageShift A (averageShift A (sumIndicator A)) 0 = 1 := by
  unfold averageShift
  rw [← expect_const hA (1 : ℝ)]
  apply expect_congr rfl
  intro a ha
  simp only [zero_add]
  rw [← expect_const hA (1 : ℝ)]
  apply expect_congr rfl
  intro b hb
  simp [sumIndicator, add_mem_add ha hb]

omit [Fintype G] in
private lemma average_off_support (A : Finset G) {x : G} (hx : x ∉ (A+A) - (A+A)) :
    averageShift A (averageShift A (sumIndicator A)) x = 0 := by
  apply expect_eq_zero
  intro a ha
  apply expect_eq_zero
  intro b hb
  apply if_neg
  intro h
  exact hx (by simpa only [add_assoc, add_sub_cancel_right] using sub_mem_sub h (add_mem_add ha hb))

omit [Fintype G] [DecidableEq G] in
private lemma complex_double_average (A : Finset G) (f : G → ℝ) (x : G) :
    smooth A (fun y => (f y : ℂ)) 2 x = (averageShift A (averageShift A f) x : ℂ) := by
  simp only [smooth, averageShift, expect_eq_sum_div_card]
  push_cast
  rfl

/-- If every member of `T` is a sufficiently good almost-period of the twice-averaged
indicator of `A+A`, the half-spectrum of `T` produces a Bohr set inside `2A-2A`. -/
theorem bohr_in_difference (A T : Finset G) (hA : A.Nonempty) (hT : T.Nonempty)
    (t : ℕ) (hden : Fintype.card G ≤ 2 ^ t * A.card)
    (hp : ∀ a ∈ T, ∀ x, |averageShift A (averageShift A (sumIndicator A)) (x+a) -
      averageShift A (averageShift A (sumIndicator A)) x| ≤ 1 / (32 * (t + 5 + 1 : ℝ))) :
    ∃ F : Finset (AddChar G ℂ),
      (F.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / T.card) ∧
      ∀ x, InBohr F (1 / ((16 : ℝ) * 2 ^ t * (F.card + 1))) x → x ∈ (A + A) - (A + A) := by
  classical
  let f := sumIndicator A
  let φ (x : G) : ℂ := f x
  let g (x : G) : ℂ := averageShift A (averageShift A f) x
  let c (χ : AddChar G ℂ) := fourierCoeff φ χ * charMean A χ ^ 2
  let k := t + 5
  let ε : ℝ := 1 / (32 * ((k : ℝ) + 1))
  have hφ (x) : ‖φ x‖ ≤ 1 := by
    dsimp [φ, f, sumIndicator]
    split <;> norm_num
  have hc (x : G) : ∑ χ, c χ * χ x = g x :=
    (smooth_expansion A φ _ (fourier_expansion φ) 2 x).symm.trans (complex_double_average A f x)
  have hmass : ∑ χ, ‖c χ‖ ≤ (2 : ℝ) ^ t := calc
    _ ≤ ∑ χ : AddChar G ℂ, ‖charMean A χ‖ ^ 2 := sum_le_sum (fun χ _ => by
      dsimp only [c]
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul_of_nonneg_right (fourierCoeff_norm hφ χ) (sq_nonneg ‖charMean A χ‖))
    _ = _ := charMean_parseval A hA
    _ ≤ _ := (div_le_iff₀ (by exact_mod_cast hA.card_pos)).2 (by exact_mod_cast hden)
  have hperiod (a) (ha : a ∈ T) (x : G) : ‖g (x+a) - g x‖ ≤ ε := by
    simpa only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ε, k, Nat.cast_add,
      Nat.cast_ofNat] using hp a ha x
  have herr (x : G) : ‖smooth T g k x - g x‖ ≤ 1 / 32 := by
    refine (smooth_close T hT g hperiod k x).trans ?_
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨F, _, hF, hspan⟩ := chang T hT
  refine ⟨F, hF, fun x hx => ?_⟩
  let δ : ℝ := 1 / (16 * 2 ^ t)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hspec : InBohr (spectrum T) δ x := by
    intro χ hχ
    refine (bohr_addSpan F (by positivity) hx χ (hspan hχ)).trans ?_
    dsimp [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < 2 ^ t by positivity]
  have hvar : ‖smooth T g k x - smooth T g k 0‖ ≤ 1 / 8 := by
    refine (smooth_bohr T hT g c hc k hδ hspec).trans
      ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans ?_)
    dsimp [δ, k]
    rw [pow_add, one_div_pow]
    have : (2 : ℝ) ^ t ≠ 0 := by positivity
    field_simp
    ring_nf
    norm_num
  by_contra hbad
  have h₀ : g 0 = 1 := by simp [g, f, average_at_zero A hA]
  have h₁ : g x = 0 := by simp [g, f, average_off_support A hbad]
  have H := dist_triangle (g x) (smooth T g k x) (g 0)
  have H' := dist_triangle (smooth T g k x) (smooth T g k 0) (g 0)
  rw [dist_comm (g x) (smooth T g k x)] at H
  simp only [dist_eq_norm] at H H'
  have hdist : ‖g x - g 0‖ = 1 := by simp [h₀, h₁]
  linarith [herr x, herr 0]

end Goldbach.Bogolyubov
