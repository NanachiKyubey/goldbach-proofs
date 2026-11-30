import GBLinnikMajorShift
import GBLinnikSineEnergy

open Finset GBLinnikCircle GBLinnikFourier
namespace GBLinnikMajor

theorem conj_wave (k : ℤ) (t : ℝ) : (starRingEnd ℂ) (wave k t) = wave (-k) t := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, Int.cast_neg]
  ring

theorem finite_parseval {ι : Type*} (s : Finset ι) (a : ι → ℝ) (f : ι → ℤ)
    (hf : Function.Injective f) :
    (∫ t in (0:ℝ)..1, ‖GBLinnikCircle.spectrum s (fun i => (a i : ℂ)) f t‖^2) =
      ∑ i ∈ s, a i^2 := by
  have hfun (t : ℝ) :
      ((‖GBLinnikCircle.spectrum s (fun i => (a i : ℂ)) f t‖^2 : ℝ):ℂ) =
      ∑ ij ∈ s ×ˢ s, (a ij.1 : ℂ) * (a ij.2 : ℂ) * wave (f ij.1 - f ij.2) t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : (starRingEnd ℂ) (GBLinnikCircle.spectrum s (fun i => (a i:ℂ)) f t) =
      GBLinnikCircle.spectrum s (fun i => (a i:ℂ)) (fun i => -f i) t := by
      simp [GBLinnikCircle.spectrum, map_sum, map_mul, conj_wave]
    rw [hconj, spectrum_mul]
    rfl
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hfun]
  have h := finite_fourier_coeff (s ×ˢ s) (fun ij => (a ij.1 : ℂ) * (a ij.2 : ℂ))
       (fun ij => f ij.1-f ij.2) 0
  simp only [sub_zero,sub_eq_zero] at h
  rw [h, sum_filter, sum_product]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp [pow_two]
  · intro j hj hji
    have hij : f i ≠ f j := fun e => hji ((hf e).symm)
    simp [hij]
  · simp [hi]

noncomputable def modelWeight (N n : ℕ) : ℝ := Real.sin (Real.pi*(n:ℝ)/N)^2

noncomputable def modelSpectrum (N : ℕ) (t : ℝ) : ℂ :=
  GBLinnikCircle.spectrum (range N) (fun n => (modelWeight N n : ℂ)) (fun n => (n : ℤ)) t

theorem modelWeight_zero (N : ℕ) : modelWeight N 0 = 0 := by simp [modelWeight]

theorem modelWeight_end {N : ℕ} (hN : 0<N) : modelWeight N N = 0 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold modelWeight
  rw [mul_div_cancel_right₀ _ hn, Real.sin_pi]
  simp

theorem modelSpectrum_eq (N : ℕ) (hN : 0<N) (t : ℝ) :
    modelSpectrum N t = primeSpectrum N (fun _ => 1) t := by
  have hR : range N = insert 0 (Ico 1 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ico]
    omega
  have hI : Ico (1:ℕ) (N+1) = insert N (Ico 1 N) := by
    ext n
    simp only [mem_insert,mem_Ico]
    omega
  unfold modelSpectrum primeSpectrum GBLinnikCircle.spectrum
  rw [hR,hI,sum_insert (by simp),sum_insert (by simp)]
  have he : sineCoeff N (fun _ => 1) N = 0 := by
    change ((1 * modelWeight N N : ℝ):ℂ) = 0
    simp [modelWeight_end hN]
  simp only [modelWeight_zero,Complex.ofReal_zero,zero_mul,he,zero_add]
  simp only [sineCoeff, one_mul]
  rfl

theorem modelSpectrum_shift (N : ℕ) (hN : 0<N) (t : ℝ) :
    (wave 1 t-1)*modelSpectrum N t =
      GBLinnikCircle.spectrum (range N) (fun n => ((modelWeight N n-modelWeight N (n+1):ℝ):ℂ))
        (fun n => (n:ℤ)+1) t := by
  have hshift :
      (∑ n ∈ range N, (modelWeight N (n+1):ℂ)*wave ((n:ℤ)+1) t) = modelSpectrum N t := by
    let f (n : ℕ) : ℂ := (modelWeight N n:ℂ)*wave (n:ℤ) t
    change _ = ∑ n ∈ range N, f n
    have h1 : (∑ n ∈ range N, (modelWeight N (n+1):ℂ)*wave ((n:ℤ)+1) t) =
        ∑ n ∈ range N, f (n+1) := by simp [f]
    rw [h1]
    have h := sum_range_succ' f N
    rw [sum_range_succ] at h
    simpa [f, modelWeight_zero, modelWeight_end hN] using h.symm
  unfold modelSpectrum GBLinnikCircle.spectrum at *
  rw [sub_mul, one_mul, mul_sum, ← hshift, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [wave_add, Complex.ofReal_sub]
  ring

theorem loss_integral {N : ℕ} (hN : 2 < N) :
    (∫ t in (0:ℝ)..1, ‖(wave 1 t-1)*modelSpectrum N t‖^2) =
      (N:ℝ)/2 * Real.sin (Real.pi/N)^2 := by
  have hn : 0<N := by omega
  simp_rw [modelSpectrum_shift N hn]
  rw [finite_parseval]
  · rw [← shift_energy hN]
    apply sum_congr rfl
    intro i hi
    unfold modelWeight
    ring
  · intro a b h
    change (a:ℤ)+1 = (b:ℤ)+1 at h
    exact_mod_cast (show (a:ℤ) = (b:ℤ) by omega)

theorem normalized_shift_loss {N : ℕ} (hN : 2 < N) :
    ((∫ t in (0:ℝ)..1, ‖(wave 1 t-1)*modelSpectrum N t‖^2) / ((3:ℝ)*N/8)) =
      4/3 * Real.sin (Real.pi/N)^2 := by
  rw [loss_integral hN]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
  ring

theorem normalized_shift_loss_upper {N : ℕ} (hN : 2 < N) :
    ((∫ t in (0:ℝ)..1, ‖(wave 1 t-1)*modelSpectrum N t‖^2) / ((3:ℝ)*N/8)) ≤
       4*Real.pi^2/(3*N^2) := by
  rw [normalized_shift_loss hN]
  have hb : 0 ≤ Real.pi/(N:ℝ) := by positivity
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=Real.pi/N)) 2
  rw [sq_abs, sq_abs] at h
  calc
    _ ≤ (4/3:ℝ)*(Real.pi/N)^2 := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

end GBLinnikMajor
#print axioms GBLinnikMajor.normalized_shift_loss_upper
