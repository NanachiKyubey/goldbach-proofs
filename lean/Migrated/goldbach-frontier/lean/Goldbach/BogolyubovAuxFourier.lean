import Goldbach.BogolyubovAuxChang

/-! Fourier smoothing, with normalized uniform measures and unnormalized character sums. -/

namespace Goldbach.Bogolyubov
open Finset
open scoped BigOperators ComplexConjugate Classical
variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 y, f y * χ (-y)

lemma fourier_expansion (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x = f x := by
  classical
  have h (χ : AddChar G ℂ) : fourierCoeff f χ * χ x = 𝔼 y, f y * χ (x - y) := by
    rw [fourierCoeff, expect_mul]
    apply expect_congr rfl
    intro y _
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← expect_sum_comm, ← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [expect_eq_sum_div_card]
  simp [mul_ite, Fintype.card_ne_zero]

lemma fourierCoeff_norm {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (χ : AddChar G ℂ) :
    ‖fourierCoeff f χ‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  exact expect_le univ_nonempty (by simpa using hf)

private lemma conj_charMean (A : Finset G) (χ : AddChar G ℂ) :
    conj (charMean A χ) = 𝔼 a ∈ A, χ (-a) := by
  simp [charMean, expect_eq_sum_div_card, AddChar.map_neg_eq_inv,
    fun a => Complex.inv_eq_conj (χ.norm_apply a)]

/-- Parseval for a normalized uniform measure on a finite set. -/
theorem charMean_parseval (A : Finset G) (hA : A.Nonempty) :
    ∑ χ : AddChar G ℂ, ‖charMean A χ‖ ^ 2 = (Fintype.card G : ℝ) / A.card := by
  classical
  have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', conj_charMean]
  have h (χ : AddChar G ℂ) : charMean A χ * (𝔼 a ∈ A, χ (-a)) =
      𝔼 a ∈ A, 𝔼 b ∈ A, χ (a-b) := by
    rw [charMean, expect_mul_expect]
    simp only [sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp_rw [h, ← expect_sum_comm, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp +contextual [expect_eq_sum_div_card, hc, sum_ite_eq, nsmul_eq_mul]

/-- Repeated averaging by a translate of `T`. -/
noncomputable def smooth (T : Finset G) (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | n + 1 => fun x => 𝔼 a ∈ T, smooth T f n (x + a)

lemma smooth_expansion (T : Finset G) (f : G → ℂ) (c : AddChar G ℂ → ℂ)
    (hc : ∀ x, ∑ χ, c χ * χ x = f x) (k : ℕ) (x : G) :
    smooth T f k x = ∑ χ, (c χ * (charMean T χ) ^ k) * χ x := by
  induction k generalizing x with
  | zero => simpa [smooth] using (hc x).symm
  | succ k ih =>
    simp only [smooth, ih, expect_sum_comm, AddChar.map_add_eq_mul, pow_succ]
    apply sum_congr rfl
    intro χ _
    calc
      _ = 𝔼 a ∈ T, ((c χ * charMean T χ ^ k) * χ x) * χ a := by
        apply expect_congr rfl
        intro a _
        ring
      _ = _ := by rw [← mul_expect]; unfold charMean; ring

omit [Fintype G] in
lemma smooth_close (T : Finset G) (hT : T.Nonempty) (f : G → ℂ) {ε : ℝ}
    (h : ∀ t ∈ T, ∀ x, ‖f (x + t) - f x‖ ≤ ε) (k : ℕ) (x : G) :
    ‖smooth T f k x - f x‖ ≤ k * ε := by
  induction k generalizing x with
  | zero => simp [smooth]
  | succ k ih =>
    rw [smooth]
    calc
      _ = ‖𝔼 t ∈ T, (smooth T f k (x + t) - f x)‖ := by simp [expect_sub_distrib, hT]
      _ ≤ _ := RCLike.norm_expect_le (K := ℂ)
      _ ≤ _ := expect_le hT (fun t ht => by
        have hh := dist_triangle (smooth T f k (x+t)) (f (x+t)) (f x)
        simp only [dist_eq_norm] at hh
        push_cast
        linarith [ih (x+t), h t ht x])

/-- The multiplier `mean_T(χ)^k` damps the complement of the half-spectrum. -/
theorem smooth_bohr (T : Finset G) (hT : T.Nonempty) (f : G → ℂ) (c : AddChar G ℂ → ℂ)
    (hc : ∀ x, ∑ χ, c χ * χ x = f x) (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : G} (hx : InBohr (spectrum T) δ x) :
    ‖smooth T f k x - smooth T f k 0‖ ≤
      (δ + 2 * (1 / 2 : ℝ) ^ k) * ∑ χ, ‖c χ‖ := by
  classical
  simp only [smooth_expansion T f c hc, AddChar.map_zero_eq_one, mul_one, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro χ _
  rw [← mul_sub_one, norm_mul, norm_mul, norm_pow]
  have hc₀ := norm_nonneg (c χ)
  have H : ‖charMean T χ‖ ^ k * ‖χ x - 1‖ ≤ δ + 2 * (1 / 2 : ℝ) ^ k := by
    by_cases hχ : χ ∈ spectrum T
    · have H₁ := pow_le_one₀ (norm_nonneg _) (charMean_norm T hT χ) (n := k)
      have H₂ := mul_le_mul H₁ (hx χ hχ) (norm_nonneg _) zero_le_one
      nlinarith [show 0 ≤ (1 / 2 : ℝ) ^ k by positivity]
    · have H₁ : ‖charMean T χ‖ ≤ 1 / 2 := le_of_lt (lt_of_not_ge (by
        simpa [spectrum] using hχ))
      have H₂ := norm_sub_le (χ x) 1
      simp only [norm_one, AddChar.norm_apply] at H₂
      nlinarith [mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H₁ k) H₂ (norm_nonneg _) (by positivity)]
  simpa [mul_assoc, mul_comm (δ + _) _] using mul_le_mul_of_nonneg_left H hc₀

end Goldbach.Bogolyubov
