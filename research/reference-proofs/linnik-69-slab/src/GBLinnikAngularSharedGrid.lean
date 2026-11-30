import GBLinnikAngularFiniteInt
import GBLinnikMajorAnalyticCompactAngularZones
open Finset Real
namespace GBLinnikAngularSharedGrid
open GBLinnikAngularRotationFixed GBLinnikAngularRotationCert GBLinnikAngularFiniteRadii
open GBLinnikCircle GBLinnikFourier GBLinnikWeights GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)

def bin (q b : ℕ) : ℕ := (256*b+q)/(2*q)

theorem bin_error {q b : ℕ} (hq : 0<q) (hb : b<q) :
    bin q b ≤ 128 ∧ |((bin q b:ℕ):ℝ)/128-(b:ℝ)/q| ≤ 1/256 := by
  let j := bin q b
  have hq' : 0<2*q := by omega
  have hl : j*(2*q)≤256*b+q := Nat.div_mul_le_self _ _
  have hu : 256*b+q < (j+1)*(2*q) := by
    exact Nat.lt_mul_of_div_lt (show (256*b+q)/(2*q)<j+1 from Nat.lt_succ_self j) hq'
  have hj : j≤128 := by
    by_contra! h
    have hp := Nat.mul_le_mul_right (2*q) (show 129≤j by omega)
    omega
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hlR : (j:ℝ)*(2*(q:ℝ))≤256*(b:ℝ)+q := by exact_mod_cast hl
  have huR : 256*(b:ℝ)+q < ((j:ℝ)+1)*(2*(q:ℝ)) := by exact_mod_cast hu
  refine ⟨hj, abs_le.mpr ⟨?_,?_⟩⟩
  · have h : (b:ℝ)/q ≤ (j:ℝ)/128+1/256 := (div_le_iff₀ hqR).mpr (by linarith [huR.le])
    linarith
  · have h : (j:ℝ)/128 - 1/256 ≤ (b:ℝ)/q := (le_div_iff₀ hqR).mpr (by linarith)
    linarith

private theorem unit_power (j : ℕ) :
    u 128 ^ j = wave (1:ℤ) ((j:ℝ)/128) := by
  have he : u 128 = Complex.exp (((2*π/(128:ℝ):ℝ):ℂ)*Complex.I) := by
    apply Complex.ext
    · exact (Complex.exp_ofReal_mul_I_re (2*π/(128:ℝ))).symm
    · exact (Complex.exp_ofReal_mul_I_im (2*π/(128:ℝ))).symm
  rw [he,← Complex.exp_nat_mul]
  unfold wave
  congr 1
  push_cast
  ring

private theorem wave_lipschitz_one (x y : ℝ) :
    ‖wave (1:ℤ) x-wave (1:ℤ) y‖ ≤ 2*π*|x-y| := by
  have he : wave (1:ℤ) x-wave (1:ℤ) y =
      wave (1:ℤ) y*(wave (1:ℤ) (x-y)-1) := by
    rw [show wave (1:ℤ) x = wave (1:ℤ) y*wave (1:ℤ) (x-y) by
      rw [←wave_add_arg]; congr 1; ring]
    ring
  rw [he,norm_mul,GBLinnikMinor.norm_wave,one_mul]
  simpa using wave_chord_le 1 (x-y)

theorem bin_sound {q b : ℕ} (hq : 0<q) (hb : b<q) :
    ‖asComplex (run 128 (bin q b))-wave (1:ℤ) ((b:ℝ)/q)‖ ≤ (1:ℝ)/40 := by
  obtain ⟨hj,hE⟩ := bin_error hq hb
  have hr := run_sound (q:=128) (by decide) (by decide) hj
  rw [unit_power] at hr
  have he := wave_lipschitz_one ((bin q b:ℝ)/128) ((b:ℝ)/q)
  have hp := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ)≤2*π)
  have ht := norm_add_le (asComplex (run 128 (bin q b))-wave (1:ℤ) ((bin q b:ℝ)/128))
    (wave (1:ℤ) ((bin q b:ℝ)/128)-wave (1:ℤ) ((b:ℝ)/q))
  rw [sub_add_sub_cancel] at ht
  have hJ : (bin q b:ℝ)≤128 := by exact_mod_cast hj
  norm_num [scale] at hr
  linarith [Real.pi_lt_d20]

end GBLinnikAngularSharedGrid
#print axioms GBLinnikAngularSharedGrid.bin_sound
