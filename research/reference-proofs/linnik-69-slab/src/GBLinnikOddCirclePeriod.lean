import GBLinnikMajorAbsolute
import GBLinnikMajorAnalyticCompactOddFrozen
import GBLinnikStrictGroupOne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Real MeasureTheory Set Finset
noncomputable section
namespace GBLinnikOddCirclePeriod
open GBLinnikCircle GBLinnikFourier GBLinnikSlabs
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMajorAnalyticCompactOddFrozen
open GBLinnikMajorAnalyticCompactGeometryPull LinnikMajorIndex

def weight (N d : ℕ) (t : ℝ) : ℂ :=
  shiftedPolynomial d (shiftSpectrum (slab N) t)*wave (-(N:ℤ)) t

def f (N d : ℕ) (t : ℝ) : ℂ :=
  (oddPrime N t)^2*weight N d t

theorem wave_period (k : ℤ) : Function.Periodic (wave k) 1 := by
  intro x
  rw [GBLinnikMajorAnalyticCompactGauss.wave_add_arg]
  have h : wave k 1 = 1 := by
    unfold wave
    simp only [Complex.ofReal_one,mul_one]
    rw [show (2:ℂ)*↑π*Complex.I*(k:ℂ) = (k:ℂ)*(2*↑π*Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [h,mul_one]

theorem general_spectrum_period {ι : Type*} (s : Finset ι) (a : ι→ℂ) (k : ι→ℤ) :
    Function.Periodic (GBLinnikCircle.spectrum s a k) 1 := by
  intro t
  unfold GBLinnikCircle.spectrum
  apply Finset.sum_congr rfl
  intro i _
  rw [wave_period (k i) t]

theorem f_period (N d : ℕ) : Function.Periodic (f N d) 1 := by
  intro t
  have h1 : Function.Periodic (oddPrime N) 1 := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog from funext (oddPrime_spectrum N)]
    exact general_spectrum_period _ _ _
  have h2 : Function.Periodic (shiftSpectrum (slab N)) 1 := general_spectrum_period _ _ _
  unfold f weight
  rw [h1,h2,wave_period]

theorem f_continuous (N d : ℕ) : Continuous (f N d) := by
  have h1 : Continuous (oddPrime N) := by
    rw [show oddPrime N = primeSpectrum N oddPrimeLog from funext (oddPrime_spectrum N)]
    exact primeSpectrum_cont _ _
  have h2 := shiftSpectrum_cont (slab N)
  unfold f weight shiftedPolynomial wave
  fun_prop

theorem same_period (N d : ℕ) (L : ℝ) :
    (∫ t in Ioc (-L) (1-L), f N d t) = ∫ t in (0:ℝ)..1, f N d t := by
  have hL : -L ≤ 1-L := by linarith
  rw [← intervalIntegral.integral_of_le hL, show (1-L:ℝ)=(-L)+1 by ring]
  simpa only [zero_add] using (f_period N d).intervalIntegral_add_eq (-L) 0

theorem major_mono {q Q : ℕ} (hq : q≤Q) (L : ℝ) : major q L ⊆ major Q L := by
  intro t ht
  simp only [major,mem_iUnion] at ht ⊢
  obtain ⟨i,hi,hm⟩ := ht
  have hp := mem_indices.mp hi
  exact ⟨i,mem_indices.mpr ⟨hp.1.trans hq,hp.2⟩,hm⟩

theorem core_same_model {Q N : ℕ} {L : ℝ} (hQ : 1≤Q) (hL : 0≤L)
    (hgeom : 8*L*(Q:ℝ)^2<1) {t : ℝ} (ht : t∈major 1 L) :
    model N Q L t = model N 1 L t := by
  simp only [major,mem_iUnion] at ht
  obtain ⟨i,hi,hm⟩ := ht
  have hp := mem_indices.mp hi
  have hq := mem_indices.mpr ⟨hp.1.trans hQ,hp.2⟩
  have hg : 8*L*(1:ℝ)^2<1 := by
    have hh : (1:ℝ)≤Q := by exact_mod_cast hQ
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 2)
      (by positivity : 0≤8*L)).trans_lt hgeom
  rw [model_of_mem_arc hL hgeom hq hm,model_of_mem_arc hL hg hi hm]

#print axioms same_period
#print axioms core_same_model
end GBLinnikOddCirclePeriod
