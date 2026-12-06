import Goldbach.DoubleSieve7Majorant
import Goldbach.DoubleSieve7SpectralEstimateZeroAggregate

namespace Goldbach.DS7

open Finset DS5Plan

noncomputable section

/-- The lifted short square at a fixed numerator frequency. The modulus
weight can include the reciprocal-square factor from the Poisson prefactor. -/
def liftedPoissonKernel (M g c K : ℕ) (H : ℝ) (f : ℤ)
    (I : Finset ℕ) (b : ℕ → ℤ → ℝ → ℂ) (weight : ℕ → ℂ) : ℂ :=
  ∑ h ∈ Icc 1 M, if hh : h = 0 then 0 else
    let _ : NeZero h := ⟨hh⟩
    if h.Coprime c then weight h *
      ∑ a ∈ liftedNumerators g h, e ((f : ℝ) * a / (g * h : ℕ)) *
        ((‖shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)
    else 0

/-- Move the positive-modulus sum inside the two residual sums and the
determinant sum after averaging over lifts. Each modulus condition is
exactly coprimality with the spectral level. -/
theorem liftedPoissonKernel_eq_modulusSums {M g c K : ℕ} (hg : 0 < g)
    (H : ℝ) (f : ℤ) (I : Finset ℕ) (b : ℕ → ℤ → ℝ → ℂ) (weight : ℕ → ℂ) :
    let W (n₁ n₂ : ℕ) (p : ℤ × ℤ) (h : ℕ) :=
      weight h * (b n₁ p.1 ((h : ℝ) / H) * (starRingEnd ℂ) (b n₂ p.2 ((h : ℝ) / H)))
    liftedPoissonKernel M g c K H f I b weight =
      if (g : ℤ) ∣ f then (g : ℂ) *
        ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ shortNumerators (K * (n₁ + n₂)),
          determinantModulusSum M (c * n₁ * n₂) K n₁ n₂ (f / (g : ℤ)) d (W n₁ n₂)
      else 0 := by
  intro W
  let D (n₁ n₂ : ℕ) := shortNumerators (K * (n₁ + n₂))
  let f₀ := f / (g : ℤ)
  let L (h n₁ n₂ : ℕ) (d : ℤ) : ℂ :=
    if hh : h = 0 then 0 else
      let _ : NeZero h := ⟨hh⟩
      if h.Coprime (c * n₁ * n₂) then
        determinantCoeff K n₁ n₂ (fun p => W n₁ n₂ p h) d *
          reducedKloosterman (h := h) (c * n₁ * n₂) f₀ d
      else 0
  have hD (n₁ n₂ : ℕ) (p : ℤ × ℤ) (hp : p ∈ shortNumerators K ×ˢ shortNumerators K) :
      shortDeterminant n₁ n₂ p ∈ D n₁ n₂ := shortDeterminant_mem hp
  by_cases hf : (g : ℤ) ∣ f
  · rw [if_pos hf]
    unfold liftedPoissonKernel
    have he (h : ℕ) (hh : h ∈ Icc 1 M) :
        (if hh₀ : h = 0 then 0 else
          let _ : NeZero h := ⟨hh₀⟩
          if h.Coprime c then weight h *
            ∑ a ∈ liftedNumerators g h, e ((f : ℝ) * a / (g * h : ℕ)) *
              ((‖shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)
          else 0) = (g : ℂ) * ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ D n₁ n₂, L h n₁ n₂ d := by
      have hh₀ := (mem_Icc.mp hh).1
      have hn : h ≠ 0 := by omega
      let : NeZero h := ⟨hn⟩
      rw [dif_neg hn]
      by_cases hc : h.Coprime c
      · rw [if_pos hc, lifted_shortPoisson_square hg hc f I K D hD b, if_pos hf, mul_left_comm]
        congr 1
        simp only [mul_sum, sum_filter]
        refine sum_congr rfl fun n₁ _ => ?_
        by_cases h₁ : n₁.Coprime h
        · rw [if_pos h₁, mul_sum]
          refine sum_congr rfl fun n₂ _ => ?_
          by_cases h₂ : n₂.Coprime h
          · rw [if_pos h₂, mul_sum]
            refine sum_congr rfl fun d _ => ?_
            have hcR : h.Coprime (c * n₁ * n₂) := (hc.mul_right h₁.symm).mul_right h₂.symm
            dsimp only [L]
            rw [dif_neg hn, if_pos hcR, ← mul_assoc]
            congr 1
            unfold determinantCoeff
            rw [mul_sum]
          · have h₂' : ¬h.Coprime n₂ := fun hcop => h₂ hcop.symm
            simp [L, hn, h₂, h₂', Nat.coprime_mul_iff_right]
        · have h₁' : ¬h.Coprime n₁ := fun hcop => h₁ hcop.symm
          simp [L, hn, h₁, h₁', Nat.coprime_mul_iff_right]
      · simp [L, hn, hc, Nat.coprime_mul_iff_right]
    calc
      _ = ∑ h ∈ Icc 1 M, (g : ℂ) * ∑ n₁ ∈ I, ∑ n₂ ∈ I, ∑ d ∈ D n₁ n₂, L h n₁ n₂ d :=
        sum_congr rfl he
      _ = _ := by
        rw [← mul_sum]
        congr 1
        rw [sum_comm]
        refine sum_congr rfl fun n₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun n₂ _ => ?_
        rw [sum_comm]
        rfl
  · unfold liftedPoissonKernel
    rw [if_neg hf]
    refine sum_eq_zero fun h hh => ?_
    have hh₀ := (mem_Icc.mp hh).1
    have hn : h ≠ 0 := by omega
    let : NeZero h := ⟨hn⟩
    rw [dif_neg hn]
    by_cases hc : h.Coprime c
    · rw [if_pos hc, lifted_shortPoisson_square hg hc f I K D hD b, if_neg hf, mul_zero]
    · exact if_neg hc

/-- The smooth modulus sum of the spectrum-weighted lifted squares is the
finite Fourier expansion in the numerator frequency. -/
theorem sum_spectrumCoeff_liftedPoissonKernel_eq {X M g c K : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc X (Y X)) (H η β : ℝ) (I : Finset ℕ)
    (b : ℕ → ℤ → ℝ → ℂ) (weight : ℕ → ℂ) :
    (∑ f ∈ differenceFrequencies X, spectrumCoeff A η β f * liftedPoissonKernel M g c K H f I b weight) =
      ∑ h ∈ Icc 1 M, if hh : h = 0 then 0 else
        let _ : NeZero h := ⟨hh⟩
        if h.Coprime c then weight h *
          ∑ a ∈ liftedNumerators g h, (spectrumMajorant A η ((a : ℝ) / (g * h : ℕ) + β) : ℂ) *
            ((‖shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
  let J (h : ℕ) (f : ℤ) : ℂ :=
    if hh : h = 0 then 0 else
      let _ : NeZero h := ⟨hh⟩
      if h.Coprime c then weight h *
        ∑ a ∈ liftedNumerators g h, e ((f : ℝ) * a / (g * h : ℕ)) *
          ((‖shortPoissonSum c I (shortNumerators K) ((h : ℝ) / H) b (a : ZMod h)‖ ^ 2 : ℝ) : ℂ)
      else 0
  change (∑ f ∈ differenceFrequencies X, spectrumCoeff A η β f * ∑ h ∈ Icc 1 M, J h f) = _
  calc
    _ = ∑ f ∈ differenceFrequencies X, ∑ h ∈ Icc 1 M, spectrumCoeff A η β f * J h f :=
      sum_congr rfl fun f _ => mul_sum (Icc 1 M) (fun h => J h f) (spectrumCoeff A η β f)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      by_cases hn : h = 0
      · simp [J, hn]
      let : NeZero h := ⟨hn⟩
      rw [dif_neg hn]
      by_cases hc : h.Coprime c
      · rw [if_pos hc]
        simp only [J, dif_neg hn, if_pos hc]
        simp_rw [mul_left_comm (spectrumCoeff A η β _) (weight h)]
        rw [← mul_sum]
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [spectrumMajorant_eq_sum hA, sum_mul]
        refine sum_congr rfl fun f _ => ?_
        have he : (f : ℝ) * ((a : ℝ) / (g * h : ℕ)) = (f : ℝ) * a / (g * h : ℕ) := by ring
        rw [he, mul_assoc]
      · simp [J, hn, hc]

/-- Pay the zero and nonzero frequency bounds using the two exact masses
of the spectrum majorant, uniformly in the common offset. -/
theorem norm_sum_spectrumCoeff_mul_le {X : ℕ} {A : Finset ℕ} {η U₀ U : ℝ}
    (hA : A ⊆ Icc X (Y X)) (hne : A.Nonempty) (hη : η ≠ 0) (β : ℝ) (F : ℤ → ℂ)
    (h₀ : ‖F 0‖ ≤ U₀) (hF : ∀ f ∈ (differenceFrequencies X).erase 0, ‖F f‖ ≤ U) :
    ‖∑ f ∈ differenceFrequencies X, spectrumCoeff A η β f * F f‖ ≤
      1 / (η ^ 2 * m A) * U₀ + ((1 - 1 / m A) / η ^ 2) * U := by
  have hmem : (0 : ℤ) ∈ differenceFrequencies X := by simp [differenceFrequencies]
  have hz : ‖spectrumCoeff A η β 0‖ = 1 / (η ^ 2 * m A) := by
    rw [spectrumCoeff_zero hne hη, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold m; positivity)]
  calc
    _ ≤ ∑ f ∈ differenceFrequencies X, ‖spectrumCoeff A η β f‖ * ‖F f‖ :=
      norm_sum_le_of_le _ (fun f _ => (norm_mul _ _).le)
    _ = (∑ f ∈ (differenceFrequencies X).erase 0, ‖spectrumCoeff A η β f‖ * ‖F f‖) +
        ‖spectrumCoeff A η β 0‖ * ‖F 0‖ :=
      (sum_erase_add (differenceFrequencies X) _ hmem).symm
    _ ≤ (∑ f ∈ (differenceFrequencies X).erase 0, ‖spectrumCoeff A η β f‖ * U) +
        ‖spectrumCoeff A η β 0‖ * U₀ :=
      add_le_add (sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hF f hf) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
    _ = _ := by rw [← sum_mul, sum_spectrumCoeff_norm_nonzero hA hne hη, hz, add_comm]

end

end Goldbach.DS7
