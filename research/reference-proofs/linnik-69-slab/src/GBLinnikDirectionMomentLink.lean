import GBLinnikPolygonDirectionChernoff
import GBLinnikTransferProjectionCap

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikDirectionMomentLink
open GBLinnikPolygon.Batch GBLinnikPolygon.Enclosure GBLinnikSlabs GBLinnikWeights
open GBLinnikCircle GBLinnikFourier GBLinnikTransfer

theorem wave_phase (k : ℕ) (x : ℝ) :
    wave (k:ℤ) x =
      Complex.exp (((2*π*((k:ℝ)*x):ℝ):ℂ)*Complex.I) := by
  unfold wave
  congr 1
  push_cast
  ring

theorem cos_phase_fract (v : ℝ) :
    cos (2*π*v) = cos (2*π*Int.fract v) := by
  have he : v=Int.fract v+(⌊v⌋:ℤ) := by unfold Int.fract; ring
  nth_rw 1 [he]
  rw [mul_add,show 2*π*(⌊v⌋:ℤ)=((⌊v⌋:ℤ):ℝ)*(2*π) by ring]
  exact (Real.cos_periodic.int_mul _) _

theorem sin_phase_fract (v : ℝ) :
    sin (2*π*v) = sin (2*π*Int.fract v) := by
  have he : v=Int.fract v+(⌊v⌋:ℤ) := by unfold Int.fract; ring
  nth_rw 1 [he]
  rw [mul_add,show 2*π*(⌊v⌋:ℤ)=((⌊v⌋:ℤ):ℝ)*(2*π) by ring]
  exact (Real.sin_periodic.int_mul _) _

def signal (K : ℕ) (p q x : ℝ) : ℝ :=
  ∑ i : Fin K, wf K (i.val+1) * dirProj p q (2*π*Int.fract ((2:ℝ)^(i.val+1)*x))

theorem actual_projection (N : ℕ) (r : Layer) (q : Fin 28) (x : ℝ) (hK : 4≤slab N) :
    (((slab N-2:ℕ):ℝ))*directionValue N r q x =
      signal (slab N) (r.hs q).real.a (r.hs q).real.b x := by
  let K := slab N
  let a := (r.hs q).real.a
  let b := (r.hs q).real.b
  have hE : 0<((K-2:ℕ):ℝ) := by exact_mod_cast (show 0<K-2 by unfold K; omega)
  have hw {i : Fin K} :
      (wave ((2^(i.val+1):ℕ):ℤ) x).re = cos (2*π*Int.fract ((2:ℝ)^(i.val+1)*x)) ∧
      (wave ((2^(i.val+1):ℕ):ℤ) x).im = sin (2*π*Int.fract ((2:ℝ)^(i.val+1)*x)) := by
    rw [wave_phase]
    constructor
    · rw [Complex.exp_ofReal_mul_I_re]
      push_cast
      exact cos_phase_fract _
    · rw [Complex.exp_ofReal_mul_I_im]
      push_cast
      exact sin_phase_fract _
  unfold directionValue eval signal shiftSpectrum GBLinnikCircle.spectrum
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  simp_rw [hw.1,hw.2]
  change ((K-2:ℕ):ℝ)*(a*(∑ i: Fin K, weight K i*
      cos (2*π*Int.fract ((2:ℝ)^(i.val+1)*x)))+
      b*(∑ i: Fin K, weight K i*sin (2*π*Int.fract ((2:ℝ)^(i.val+1)*x))))=_
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold weight dirProj
  field_simp
  ring

theorem actual_moment (N : ℕ) (r : Layer) (q : Fin 28) (x t : ℝ) (hK : 4≤slab N) :
    Real.exp ((t*((slab N-2:ℕ):ℝ))*directionValue N r q x) =
      ∏ i : Fin (slab N), Real.exp (t*wf (slab N) (i.val+1) *
        dirProj (r.hs q).real.a (r.hs q).real.b (2*π*Int.fract ((2:ℝ)^(i.val+1)*x))) := by
  rw [mul_assoc,actual_projection N r q x hK]
  unfold signal
  rw [Finset.mul_sum,Real.exp_sum]
  apply prod_congr rfl
  intro i hi
  congr 1
  ring

#print axioms actual_moment
end GBLinnikDirectionMomentLink
