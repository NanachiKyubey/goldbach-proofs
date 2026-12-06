import Goldbach.DoubleSieve7SpectralEstimateMass
import Goldbach.DoubleSieve7SpectralEstimateProjection
import Goldbach.DoubleSieve7PoissonDyadProject
import Goldbach.DoubleSieve5TypeI2ShellTapered

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5TypeI2Shell

noncomputable section

theorem dyadPoissonSum_unitsMap {g h a c K : ℕ} [NeZero h] [NeZero (g * h)]
    (ha : a.Coprime (g * h)) (H : ℝ) (I : Finset ℕ) (b : ℕ → ℤ → ℝ → ℂ) :
    let hh : h ∣ g * h := dvd_mul_left _ _
    shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b
      (ZMod.unitsMap hh (ZMod.unitOfCoprime a ha) : ZMod h) =
      dyadPoissonSum c K H I b h a := by
  intro hh
  rw [dyadPoissonSum, dif_neg (NeZero.ne h)]
  congr 1
  change (ZMod.cast (↑(ZMod.unitOfCoprime a ha) : ZMod (g * h)) : ZMod h) = a
  rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hh]

/-- Projection of the Poisson approximation subtracts the same mean on
all the lifts. The totient in its denominator costs a divisor factor. -/
theorem norm_project_dyad_sub_le {g h c K : ℕ} [NeZero h] [NeZero (g * h)]
    (hc : h.Coprime c) (I : Finset ℕ) (u : ℝ) (b : ℕ → ℤ → ℝ → ℂ) {P U : ℝ} (hP : 0 ≤ P)
    (hU : 0 ≤ U) (hb₀ : ∀ n ∈ I, b n 0 u = 0)
    (hb : ∀ n ∈ I, ∀ k ∈ shortNumerators K, ‖b n k u‖ ≤ U) (a : (ZMod (g * h))ˣ) :
    let F (v : (ZMod (g * h))ˣ) := (P : ℂ) * shortPoissonSum c I (shortNumerators K) u b
      (ZMod.unitsMap (dvd_mul_left h g) v : ZMod h)
    ‖project F a - F a‖ ≤ P * (I.card : ℝ) * U * (2 * K * (h.divisors.card : ℝ) ^ 2) / h := by
  intro F
  let G (v : (ZMod h)ˣ) := shortPoissonSum c I (shortNumerators K) u b (v : ZMod h)
  have hmean := norm_shortPoisson_mean_le hc.symm I u b hU hb₀ hb
  have hφ : 0 < (h.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos h))
  have hφτ : (h : ℝ) ≤ (h.divisors.card : ℝ) * (h.totient : ℝ) := by
    exact_mod_cast Linnik4Model.le_card_divisors_mul_totient h (NeZero.pos h)
  have hInv : (h.totient : ℝ)⁻¹ ≤ (h.divisors.card : ℝ) / h := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos h))).mpr
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hφ).mpr hφτ
  change ‖project (fun v => (P : ℂ) * G (ZMod.unitsMap (dvd_mul_left h g) v)) a -
    (P : ℂ) * G (ZMod.unitsMap (dvd_mul_left h g) a)‖ ≤ _
  rw [project_smul, project_unitsMap, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP]
  rw [project, sub_sub_cancel_left, norm_neg]
  calc
    _ ≤ P * ((I.card : ℝ) * U * (2 * K * h.divisors.card) / h.totient) :=
      mul_le_mul_of_nonneg_left hmean hP
    _ ≤ P * ((I.card : ℝ) * U * (2 * K * h.divisors.card) * ((h.divisors.card : ℝ) / h)) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = _ := by ring

/-- The original numerator mass is bounded by the enlarged Poisson mass
and the squared uniform approximation error. -/
theorem weightedDyad_le_of_approx {X g c K : ℕ} {H A B η β E : ℝ}
    {D S I : Finset ℕ} (hg : 0 < g) (hH : 0 < H) (hη : 0 < η) (hne : S.Nonempty)
    (hD : ∀ h ∈ D, H ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * H ∧ h.Coprime c ∧ g * h ≤ Q X)
    (b : ℕ → ℤ → ℝ → ℂ) (T : ℕ → ℕ → ℂ)
    (hT : ∀ h ∈ D, ∀ a ∈ reducedNumerators (g * h),
      ‖T h a - ((A * B / h : ℝ) : ℂ) * dyadPoissonSum c K H I b h a‖ ≤ E) :
    (∑ h ∈ D, ∑ a ∈ reducedNumerators (g * h),
      spectrumMajorant S η ((a : ℝ) / (g * h : ℕ) + β) * ‖T h a‖ ^ 2) ≤
      2 * weightedPoissonMass g c K H A B η β S I b + 2 * E ^ 2 / η ^ 2 * x X := by
  let W (h a : ℕ) := spectrumMajorant S η ((a : ℝ) / (g * h : ℕ) + β)
  let U (h a : ℕ) := ((A * B / h : ℝ) : ℂ) * dyadPoissonSum c K H I b h a
  have hCard (h : ℕ) (hh : h ∈ D) : ((reducedNumerators (g * h)).card : ℝ) ≤ Q X := by
    exact_mod_cast ((card_filter_le _ _).trans (by simpa using (hD h hh).2.2.2) :
      (reducedNumerators (g * h)).card ≤ Q X)
  have hDcard : (D.card : ℝ) ≤ Q X := by
    have hd : D ⊆ Icc 1 (Q X) := by
      intro h hh
      have hh₀ : 0 < h := Nat.cast_pos.mp (hH.trans_le (hD h hh).1)
      exact mem_Icc.mpr ⟨hh₀, (Nat.le_mul_of_pos_left h hg).trans (hD h hh).2.2.2⟩
    exact_mod_cast (show D.card ≤ Q X by simpa [Nat.card_Icc] using card_le_card hd)
  have hsize : (Q X : ℝ) ^ 2 ≤ x X :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg _))
  have hMass :
      (∑ h ∈ D, ∑ a ∈ reducedNumerators (g * h), W h a * ‖U h a‖ ^ 2) ≤
        weightedPoissonMass g c K H A B η β S I b :=
    sum_dyadic_le_bumped_lifts hH (fun h hh => ⟨(hD h hh).1, (hD h hh).2.1, (hD h hh).2.2.1⟩)
      (fun h a => W h a * ‖U h a‖ ^ 2) (fun _ _ => mul_nonneg (spectrumMajorant_nonneg _ _ _) (sq_nonneg _))
  have hlocal (h : ℕ) (hh : h ∈ D) (a : ℕ) (ha : a ∈ reducedNumerators (g * h)) :
      W h a * ‖T h a‖ ^ 2 ≤ 2 * (W h a * ‖U h a‖ ^ 2) + 2 * E ^ 2 / η ^ 2 := by
    have hs : ‖T h a‖ ^ 2 ≤ 2 * (‖U h a‖ ^ 2 + E ^ 2) := calc
      _ = ‖U h a + (T h a - U h a)‖ ^ 2 := by rw [add_sub_cancel]
      _ ≤ 2 * (‖U h a‖ ^ 2 + ‖T h a - U h a‖ ^ 2) := norm_add_sq_le _ _
      _ ≤ _ := by gcongr; exact hT h hh a ha
    calc
      _ ≤ W h a * (2 * (‖U h a‖ ^ 2 + E ^ 2)) :=
        mul_le_mul_of_nonneg_left hs (spectrumMajorant_nonneg _ _ _)
      _ = 2 * (W h a * ‖U h a‖ ^ 2) + W h a * (2 * E ^ 2) := by ring
      _ ≤ _ := by
        have hweight := spectrumMajorant_le_inv_sq hne hη ((a : ℝ) / (g * h : ℕ) + β)
        have h' : W h a * (2 * E ^ 2) ≤ 2 * E ^ 2 / η ^ 2 :=
          (mul_le_mul_of_nonneg_right hweight (show 0 ≤ 2 * E ^ 2 by positivity)).trans_eq (by ring)
        exact add_le_add le_rfl h'
  have hCardSum : (∑ h ∈ D, ((reducedNumerators (g * h)).card : ℝ)) ≤ x X := calc
    _ ≤ ∑ _h ∈ D, (Q X : ℝ) := sum_le_sum hCard
    _ ≤ (Q X : ℝ) ^ 2 := by
      rw [sum_const, nsmul_eq_mul, pow_two]
      exact mul_le_mul_of_nonneg_right hDcard (Nat.cast_nonneg _)
    _ ≤ _ := hsize
  calc
    _ ≤ ∑ h ∈ D, ∑ a ∈ reducedNumerators (g * h),
        (2 * (W h a * ‖U h a‖ ^ 2) + 2 * E ^ 2 / η ^ 2) :=
      sum_le_sum (fun h hh => sum_le_sum (fun a ha => hlocal h hh a ha))
    _ = 2 * (∑ h ∈ D, ∑ a ∈ reducedNumerators (g * h), W h a * ‖U h a‖ ^ 2) +
        (2 * E ^ 2 / η ^ 2) * (∑ h ∈ D, ((reducedNumerators (g * h)).card : ℝ)) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    _ ≤ _ := by gcongr

end

end Goldbach.DS7
