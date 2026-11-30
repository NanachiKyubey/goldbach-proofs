import GBLinnikConvolution

open Finset
namespace GBLinnikCircle
open GBLinnikFourier GBLinnikConvolution GBLinnikWeights GBLinnikSigned GBLinnikSlabs

noncomputable def spectrum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → ℤ) (t : ℝ) : ℂ :=
  ∑ i ∈ s, a i * wave (f i) t

theorem spectrum_mul {ι κ : Type*} (s : Finset ι) (u : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (f : ι → ℤ) (g : κ → ℤ) (t : ℝ) :
    spectrum s a f t * spectrum u b g t =
      spectrum (s ×ˢ u) (fun i => a i.1 * b i.2) (fun i => f i.1 + g i.2) t := by
  unfold spectrum
  rw [Finset.sum_product, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [wave_add]
  ring

theorem spectrum_shift_integral {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → ℤ) (m : ℤ) :
    (∫ t in (0:ℝ)..1, spectrum s a f t * wave (-m) t) =
      ∑ i ∈ s.filter (fun i => f i=m), a i := by
  have h (t : ℝ) : spectrum s a f t * wave (-m) t =
      ∑ i ∈ s, a i * wave (f i-m) t := by
    unfold spectrum
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [sub_eq_add_neg,wave_add]
    ring
  simp_rw [h]
  exact finite_fourier_coeff s a f m

noncomputable def sineCoeff (N : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  (a n * Real.sin (Real.pi*(n:ℝ)/N)^2 : ℝ)

noncomputable def primeSpectrum (N : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℂ :=
  spectrum (Ico 1 (N+1)) (sineCoeff N a) (fun n => (n:ℤ)) t

noncomputable def shiftSpectrum (L : ℕ) (t : ℝ) : ℂ :=
  spectrum (univ : Finset (Fin L)) (fun m => (weight L m : ℂ)) (fun m => (2^((m:ℕ)+1):ℕ)) t

theorem primeSpectrum_cont (N : ℕ) (a : ℕ → ℝ) : Continuous (primeSpectrum N a) := by
  unfold primeSpectrum spectrum wave
  fun_prop

theorem shiftSpectrum_cont (L : ℕ) : Continuous (shiftSpectrum L) := by
  unfold shiftSpectrum spectrum wave
  fun_prop

theorem primeSquareSpectrum (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (primeSpectrum N a t)^2 = spectrum (Ico 1 (N+1) ×ˢ Ico 1 (N+1))
      (fun nm => sineCoeff N a nm.1 * sineCoeff N a nm.2)
      (fun nm => (nm.1:ℤ)+(nm.2:ℤ)) t := by
  rw [pow_two]
  unfold primeSpectrum
  exact spectrum_mul ..

theorem shiftPowerSpectrum (L j : ℕ) (t : ℝ) :
    (shiftSpectrum L t)^j = spectrum (univ : Finset (Fin j → Fin L))
      (fun v => ∏ i, (weight L (v i) : ℂ)) (fun v => (shift v : ℤ)) t := by
  unfold shiftSpectrum spectrum
  rw [power_wave_expansion]
  apply sum_congr rfl
  intro v hv
  unfold shift
  push_cast
  rfl

theorem no_pair_when_excess {N k : ℕ} (hk : N ≤ k) (a : ℕ → ℂ) :
    (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1), if (p:ℤ)+(q:ℤ)+k=N then a p*a q else 0) = 0 := by
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro q hq
  rw [if_neg]
  have h1 := (mem_Ico.mp hp).1
  omega

theorem pair_cast_conv {N M : ℕ} (a : ℕ → ℝ) :
    (∑ p ∈ Ico 1 M, sineCoeff N a p*sineCoeff N a (M-p)) = (conv N M a : ℂ) := by
  unfold conv
  push_cast
  apply sum_congr rfl
  intro p hp
  unfold sineCoeff
  push_cast
  ring

theorem coeff_one_moment (N L j : ℕ) (a : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, (primeSpectrum N a t)^2 * (shiftSpectrum L t)^j * wave (-(N:ℤ)) t)
     = (moment N L j a : ℂ) := by
  have hexp (t : ℝ) : (primeSpectrum N a t)^2*(shiftSpectrum L t)^j =
    spectrum ((univ : Finset (Fin j → Fin L)) ×ˢ (Ico 1 (N+1) ×ˢ Ico 1 (N+1)))
      (fun s => (∏ i, (weight L (s.1 i) : ℂ)) *
        (sineCoeff N a s.2.1*sineCoeff N a s.2.2))
      (fun s => (shift s.1 : ℤ)+((s.2.1:ℤ)+(s.2.2:ℤ))) t := by
    rw [mul_comm ((primeSpectrum N a t)^2),primeSquareSpectrum,shiftPowerSpectrum,spectrum_mul]
  simp_rw [hexp]
  rw [spectrum_shift_integral,sum_filter,Finset.sum_product]
  unfold moment
  push_cast
  apply sum_congr rfl
  intro v hv
  simp only [Finset.sum_product]
  let k := shift v
  have fac : (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1),
      if (p:ℤ)+(q:ℤ)+k=N then (∏ i, (weight L (v i) : ℂ))*(sineCoeff N a p*sineCoeff N a q) else 0) =
      (∏ i, (weight L (v i) : ℂ)) *
      (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1),
        if (p:ℤ)+(q:ℤ)+k=N then sineCoeff N a p*sineCoeff N a q else 0) := by
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    split <;> simp
  have hcomm (p q : ℕ) : (k:ℤ)+((p:ℤ)+(q:ℤ)) = (p:ℤ)+(q:ℤ)+k := by ring
  simp only [← hcomm] at fac
  change (∑ p ∈ Ico 1 (N+1), ∑ q ∈ Ico 1 (N+1),
    if (k:ℤ)+((p:ℤ)+(q:ℤ))=N then (∏ i, (weight L (v i) : ℂ))*(sineCoeff N a p*sineCoeff N a q) else 0) = _
  rw [fac]
  have h1 (p q : ℕ) : ((k:ℤ)+((p:ℤ)+(q:ℤ))=N) ↔
      (p:ℤ)+(q:ℤ)+k=N := by rw [hcomm]
  simp only [h1]
  by_cases hk : k<N
  · have ht (p q : ℕ) : ((p:ℤ)+(q:ℤ)+k=N) ↔ p+q=N-k := by omega
    simp only [ht, pair_restrict (Nat.sub_le N k),pair_cast_conv]
    simp [k] at hk
    simp [hk,k]
  · rw [no_pair_when_excess (Nat.le_of_not_gt hk)]
    simp [k] at hk
    simp [hk,k]

theorem weighted_circle (N d : ℕ) (hd : d ≤ 12) (a : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, (primeSpectrum N a t)^2 *
      shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t) =
      (weighted N d a : ℂ) := by
  have h (t : ℝ) :
      (primeSpectrum N a t)^2 *
        shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t =
      ∑ r ∈ range (d+1), (signedCoeff d r : ℂ) *
        ((primeSpectrum N a t)^2 * (shiftSpectrum (slab N) t)^(12-r) * wave (-(N:ℤ)) t) := by
    rw [shiftedPolynomial_sum d hd,mul_sum,sum_mul]
    apply sum_congr rfl
    intro r hr
    unfold signedCoeff
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · unfold weighted
    push_cast
    apply sum_congr rfl
    intro r hr
    rw [intervalIntegral.integral_const_mul,coeff_one_moment]
  · intro r hr
    apply Continuous.intervalIntegrable
    have hp := primeSpectrum_cont N a
    have hg := shiftSpectrum_cont (slab N)
    unfold wave
    fun_prop

theorem frozen_from_integral
    (h : GBLinnikFrozenAssembly.printedGRH → ∀ N : ℕ, baseN < N → Even N →
      slab N ∈ Finset.Icc 71 139 → ∃ d, 7 ≤ d ∧ d ≤ 10 ∧
      (N : ℝ)/9000 < (∫ t in (0:ℝ)..1,
        (primeSpectrum N ArithmeticFunction.vonMangoldt t)^2 *
        shiftedPolynomial d (shiftSpectrum (slab N) t) * wave (-(N:ℤ)) t).re) :
    GBLinnikFrozenAssembly.frozen := by
  apply GBLinnikWeightedAssembly.frozen_from_explicit_circle
  intro hG N hN he hsl
  obtain ⟨d,hd,hD,hW⟩ := h hG N hN he hsl
  rw [weighted_circle N d (hD.trans (by decide))] at hW
  exact ⟨d,hd,hD,by simpa only [Complex.ofReal_re] using hW⟩

end GBLinnikCircle
#print axioms GBLinnikCircle.coeff_one_moment
#print axioms GBLinnikCircle.frozen_from_integral
