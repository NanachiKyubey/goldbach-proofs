import Goldbach.DoubleSieve7SpectralEstimateFixedDyad

namespace Goldbach.DS7

open Finset DS5Plan
open scoped ContDiff

noncomputable section

theorem spectrumMajorant_le_inv_sq {S : Finset ℕ} {η : ℝ}
    (hne : S.Nonempty) (hη : 0 < η) (β : ℝ) :
    spectrumMajorant S η β ≤ 1 / η ^ 2 := by
  have hm : 0 < m S := Nat.cast_pos.mpr hne.card_pos
  have hnorm : ‖srAhat S β‖ ≤ m S := by
    unfold srAhat
    exact (norm_sum_le_of_le _ (fun n _ => (ModelMajor.norm_e _).le)).trans_eq (by simp [m, nsmul_eq_mul])
  unfold spectrumMajorant
  apply (div_le_iff₀ (sq_pos_of_pos (mul_pos hη hm))).2
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by field_simp)

/-- The common unprojected rectangle sum at a natural numerator. -/
def dyadPoissonSum (c K : ℕ) (H : ℝ) (I : Finset ℕ) (b : ℕ → ℤ → ℝ → ℂ) (h a : ℕ) : ℂ :=
  if hh : h = 0 then 0 else
    let _ : NeZero h := ⟨hh⟩
    shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)

/-- The smooth majorant sum after lifting the numerators of a dyad. -/
def weightedPoissonMass (g c K : ℕ) (H A B η β : ℝ) (S I : Finset ℕ) (b : ℕ → ℤ → ℝ → ℂ) : ℝ :=
  ∑ h ∈ (Icc 1 ⌈(5 / 2 : ℝ) * H⌉₊).filter (fun h => h.Coprime c),
    modulusBump ((h : ℝ) / H) * ∑ a ∈ liftedNumerators g h,
      spectrumMajorant S η ((a : ℝ) / (g * h : ℕ) + β) *
        ‖((A * B / h : ℝ) : ℂ) * dyadPoissonSum c K H I b h a‖ ^ 2

private theorem weightedPoissonMass_eq {X g c K : ℕ} {H A B η β : ℝ}
    {S I : Finset ℕ} (hH : 0 < H) (hS : S ⊆ Icc X (Y X)) (b : ℕ → ℤ → ℝ → ℂ) :
    (weightedPoissonMass g c K H A B η β S I b : ℂ) =
      (((A * B / H) ^ 2 : ℝ) : ℂ) *
        ∑ f ∈ differenceFrequencies X, spectrumCoeff S η β f *
          liftedPoissonKernel ⌈(5 / 2 : ℝ) * H⌉₊ g c K H f I b (fun h => poissonModulusWeight ((h : ℝ) / H)) := by
  rw [sum_spectrumCoeff_liftedPoissonKernel_eq hS]
  unfold weightedPoissonMass
  push_cast
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun h hs => ?_
  have hpos := (mem_Icc.mp hs).1
  have hne : h ≠ 0 := by omega
  let : NeZero h := ⟨hne⟩
  rw [dif_neg hne]
  by_cases hc : h.Coprime c
  · simp only [if_pos hc, dyadPoissonSum, dif_neg hne, norm_mul, mul_pow, Complex.ofReal_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have hn := poissonModulusWeight_normalization A B H h hH (Nat.cast_pos.mpr hpos)
    have hr : ((poissonModulusWeight ((h : ℝ) / H)).re : ℂ) = poissonModulusWeight ((h : ℝ) / H) := by
      rw [poissonModulusWeight, Complex.ofReal_re]
    have hn' := congrArg Complex.ofReal hn
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast, hr] at hn'
    have hscl : ‖(A : ℂ) * (B : ℂ) / (h : ℂ)‖ ^ 2 = (A * B / (h : ℝ)) ^ 2 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hscl' : (‖(A : ℂ) * (B : ℂ) / (h : ℂ)‖ : ℂ) ^ 2 =
        ((A : ℂ) * (B : ℂ) / (h : ℂ)) ^ 2 := by
      rw [← Complex.ofReal_pow, hscl]
      push_cast
      rfl
    rw [hscl']
    calc
      _ = (((A : ℂ) * (B : ℂ) / (h : ℂ)) ^ 2 * (modulusBump ((h : ℝ) / H) : ℂ)) *
        ((spectrumMajorant S η ((a : ℝ) / (g * h : ℕ) + β) : ℂ) *
          ((‖shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)) := by
        push_cast
        ring
      _ = _ := by
        rw [hn']
        push_cast
        ring
  · simp [hc]

/-- Bound the enlarged positive mass with the fixed Poisson prefactor
restored and the two Fourier masses paid separately. -/
theorem published_weightedPoissonMass_le (hP : PublishedKloostermanBoundWith (1 / 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X g c K N : ℕ) (S I : Finset ℕ) (H A B F Z η β : ℝ)
      (b : ℕ → ℤ → ℝ → ℂ),
      S ⊆ Icc X (Y X) → S.Nonempty → 0 < η →
      0 < g → SpectralDyadScales X c K N I H F Z ε →
      (∀ n₁ ∈ I, ∀ n₂ ∈ I, ∀ p ∈ shortNumerators K ×ˢ shortNumerators K,
        ContDiff ℝ ∞ (fun u => b n₁ p.1 u * (starRingEnd ℂ) (b n₂ p.2 u)) ∧
        ∀ j ≤ (10 : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) 4,
          ‖iteratedFDeriv ℝ j (fun v => b n₁ p.1 v * (starRingEnd ℂ) (b n₂ p.2 v)) u‖ ≤ Z) →
      weightedPoissonMass g c K H A B η β S I b ≤
        C * g * (A * B / H) ^ 2 * (H ^ 2 * F ^ 2) * (Z ^ 10 / η ^ 2) *
          (1 / m S + H⁻¹ + (H / F ^ 2) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC, bound⟩ := published_liftedPoissonKernel_bound hP ε hε
  refine ⟨C, hC, ?_⟩
  intro X g c K N S I H A B F Z η β b hS hne hη hg hs hW
  let P := H / F ^ 2
  let M := ⌈(5 / 2 : ℝ) * H⌉₊
  let Tk (f : ℤ) := liftedPoissonKernel M g c K H f I b (fun h => poissonModulusWeight ((h : ℝ) / H))
  let E := C * g * (H ^ 2 * F ^ 2) * Z ^ 10
  have hH : 0 < H := zero_lt_one.trans_le hs.modulus
  have hF : 0 < F := zero_lt_one.trans_le hs.short
  have hz := zero_le_one.trans hs.loss
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hmem (f : ℤ) (hf : f ∈ differenceFrequencies X) : f.natAbs ≤ X :=
    intAbs_le_of_mem_shortNumerators hf
  have hTk₀ : ‖Tk 0‖ ≤ E := by
    simpa [Tk, E, M] using bound X g c K N I H F Z b hg hs hW 0 (by simp)
  have hTk (f : ℤ) (hf : f ∈ (differenceFrequencies X).erase 0) :
      ‖Tk f‖ ≤ E * (H⁻¹ + P ^ (-(1 / 2) : ℝ)) := by
    simpa only [if_neg (ne_of_mem_erase hf)] using bound X g c K N I H F Z b hg hs hW f
      (hmem f (mem_of_mem_erase hf))
  have hMass : 0 ≤ weightedPoissonMass g c K H A B η β S I b := by
    unfold weightedPoissonMass
    exact sum_nonneg fun h _ => mul_nonneg (modulusBump_nonneg _)
      (sum_nonneg fun a _ => mul_nonneg (spectrumMajorant_nonneg _ _ _) (sq_nonneg _))
  have hm : 0 < m S := Nat.cast_pos.mpr hne.card_pos
  have hsmall : (1 - 1 / m S) / η ^ 2 ≤ 1 / η ^ 2 :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
  calc
    _ = ‖(weightedPoissonMass g c K H A B η β S I b : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMass]
    _ = (A * B / H) ^ 2 * ‖∑ f ∈ differenceFrequencies X, spectrumCoeff S η β f * Tk f‖ := by
      rw [weightedPoissonMass_eq hH hS b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ (A * B / H) ^ 2 * (1 / (η ^ 2 * m S) * E +
          ((1 - 1 / m S) / η ^ 2) * (E * (H⁻¹ + P ^ (-(1 / 2) : ℝ)))) :=
      mul_le_mul_of_nonneg_left (norm_sum_spectrumCoeff_mul_le hS hne hη.ne' β Tk hTk₀ hTk) (sq_nonneg _)
    _ ≤ (A * B / H) ^ 2 * (1 / (η ^ 2 * m S) * E +
          (1 / η ^ 2) * (E * (H⁻¹ + P ^ (-(1 / 2) : ℝ)))) := by gcongr
    _ = _ := by dsimp [E]; field_simp; ring

end

end Goldbach.DS7
