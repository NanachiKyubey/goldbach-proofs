import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve5TypeI2ShellSpectrum

namespace Goldbach.DS7

open Finset

noncomputable section

private def pairDifference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

/-- Ordered pairs of elements of `A` with signed difference `f`. -/
def differenceCount (A : Finset ℕ) (f : ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p => pairDifference p = f).card

def differenceFrequencies (X : ℕ) : Finset ℤ := Icc (-(X : ℤ)) X

private theorem pairDifference_mem {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X))
    {p : ℕ × ℕ} (hp : p ∈ A ×ˢ A) : pairDifference p ∈ differenceFrequencies X := by
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  have h₁ := mem_Icc.mp (hA hp₁)
  have h₂ := mem_Icc.mp (hA hp₂)
  unfold Y at h₁ h₂
  simp only [differenceFrequencies, mem_Icc, pairDifference]
  omega

theorem differenceCount_eq_zero {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X))
    {f : ℤ} (hf : f ∉ differenceFrequencies X) : differenceCount A f = 0 := by
  apply card_eq_zero.mpr
  exact filter_eq_empty_iff.mpr fun _ hp he => hf (he ▸ pairDifference_mem hA hp)

theorem differenceCount_zero (A : Finset ℕ) : differenceCount A 0 = A.card := by
  unfold differenceCount
  refine card_nbij' Prod.fst (fun n => (n, n)) ?_ ?_ ?_ ?_
  · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
  · exact fun n hn => mem_filter.mpr ⟨mem_product.mpr ⟨hn, hn⟩, sub_self _⟩
  · rintro ⟨u, v⟩ hp
    have he := (mem_filter.mp hp).2
    change (u : ℤ) - v = 0 at he
    have huv : u = v := by omega
    simp [huv]
  · exact fun _ _ => rfl

theorem sum_differenceCount {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X)) :
    (∑ f ∈ differenceFrequencies X, differenceCount A f) = A.card ^ 2 := by
  rw [pow_two, ← card_product]
  exact (card_eq_sum_card_fiberwise (fun _ hp => pairDifference_mem hA hp)).symm

/-- The Fourier majorant of the level-`η` rich spectrum. -/
def spectrumMajorant (A : Finset ℕ) (η α : ℝ) : ℝ := ‖srAhat A α‖ ^ 2 / (η * m A) ^ 2

/-- The coefficient at a fixed offset `β`. -/
def spectrumCoeff (A : Finset ℕ) (η β : ℝ) (f : ℤ) : ℂ :=
  (((differenceCount A f : ℝ) / (η * m A) ^ 2 : ℝ) : ℂ) * e ((f : ℝ) * β)

theorem spectrumMajorant_nonneg (A : Finset ℕ) (η α : ℝ) :
    0 ≤ spectrumMajorant A η α := by unfold spectrumMajorant; positivity

theorem one_le_spectrumMajorant {A : Finset ℕ} {η α : ℝ}
    (hη : 0 < η * m A) (hα : η * m A ≤ ‖srAhat A α‖) :
    1 ≤ spectrumMajorant A η α := by
  exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by
    rw [one_mul]; exact pow_le_pow_left₀ hη.le hα _)

theorem spectrumMajorant_add_int (A : Finset ℕ) (η α : ℝ) (j : ℤ) :
    spectrumMajorant A η (α + j) = spectrumMajorant A η α := by
  rw [spectrumMajorant, DoubleSieve5TypeI2Shell.ahat_add_int, ← spectrumMajorant]

private theorem srAhat_sq_eq_pairs (A : Finset ℕ) (α : ℝ) :
    ((‖srAhat A α‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ A ×ˢ A, e ((pairDifference p : ℝ) * α) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', srAhat, map_sum, sum_mul, sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fourier.conj_e, ← Fourier.e_add]
  congr 1
  push_cast [pairDifference]
  ring

theorem spectrumMajorant_eq_sum {X : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc X (Y X))
    (η α β : ℝ) :
    (spectrumMajorant A η (α + β) : ℂ) =
      ∑ f ∈ differenceFrequencies X, spectrumCoeff A η β f * e ((f : ℝ) * α) := by
  rw [spectrumMajorant, Complex.ofReal_div, srAhat_sq_eq_pairs,
    ← sum_fiberwise_of_maps_to' (fun _ hp => pairDifference_mem hA hp)
      (fun f => e ((f : ℝ) * (α + β))), sum_div]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_add, Fourier.e_add]
  simp only [spectrumCoeff, differenceCount, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

theorem spectrumCoeff_norm (A : Finset ℕ) (η β : ℝ) (f : ℤ) :
    ‖spectrumCoeff A η β f‖ = (differenceCount A f : ℝ) / (η * m A) ^ 2 := by
  rw [spectrumCoeff, norm_mul, ModelMajor.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem spectrumCoeff_zero {A : Finset ℕ} {η : ℝ} (hA : A.Nonempty) (hη : η ≠ 0) (β : ℝ) :
    spectrumCoeff A η β 0 = ((1 / (η ^ 2 * m A) : ℝ) : ℂ) := by
  have hm : m A ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have he : (differenceCount A 0 : ℝ) / (η * m A) ^ 2 = 1 / (η ^ 2 * m A) := by
    rw [differenceCount_zero, ← m]
    field_simp
  simp [spectrumCoeff, he, e]

theorem sum_spectrumCoeff_norm {X : ℕ} {A : Finset ℕ} {η : ℝ}
    (hA : A ⊆ Icc X (Y X)) (hne : A.Nonempty) (hη : η ≠ 0) (β : ℝ) :
    (∑ f ∈ differenceFrequencies X, ‖spectrumCoeff A η β f‖) = 1 / η ^ 2 := by
  have hm : m A ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  simp_rw [spectrumCoeff_norm, ← sum_div]
  have hsum := congrArg (fun n : ℕ => (n : ℝ)) (sum_differenceCount hA)
  push_cast at hsum
  rw [hsum, ← m]
  field_simp

theorem sum_spectrumCoeff_norm_nonzero {X : ℕ} {A : Finset ℕ} {η : ℝ}
    (hA : A ⊆ Icc X (Y X)) (hne : A.Nonempty) (hη : η ≠ 0) (β : ℝ) :
    (∑ f ∈ (differenceFrequencies X).erase 0, ‖spectrumCoeff A η β f‖) =
      (1 - 1 / m A) / η ^ 2 := by
  have h0 : (0 : ℤ) ∈ differenceFrequencies X := by simp [differenceFrequencies]
  have hs := sum_erase_add (differenceFrequencies X) (fun f => ‖spectrumCoeff A η β f‖) h0
  rw [sum_spectrumCoeff_norm hA hne hη, spectrumCoeff_zero hne hη, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by unfold m; positivity)] at hs
  rw [eq_sub_iff_add_eq.mpr hs]
  have hm : m A ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  field_simp

end

end Goldbach.DS7
