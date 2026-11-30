import GBLinnikShortQ0NumericTransfer
import GBLinnikShortQ0Weights00
import GBLinnikShortQ0Weights01
import GBLinnikShortQ0Weights02
import GBLinnikShortQ0Numeric1_71
import GBLinnikShortQ0Weights10
import GBLinnikShortQ0Weights11
import GBLinnikShortQ0Weights12
import GBLinnikShortQ0Numeric2_71
import GBLinnikShortQ0Weights20
import GBLinnikShortQ0Weights21
import GBLinnikShortQ0Weights22
import GBLinnikShortQ0Numeric3_71
import GBLinnikShortQ0Weights30
import GBLinnikShortQ0Weights31
import GBLinnikShortQ0Weights32
open MeasureTheory Set
noncomputable section
namespace GBLinnikShortQ0Slab71
open GBLinnikGatedAxisWide GBLinnikShortQ0Input GBLinnikShortQ0Targets
open GBLinnikShortQ0Numeric GBLinnikShortQ0NumericTransfer
open GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTableArithmetic
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge

def arrA (q : Fin 4) : List ℕ := (#[w00,w10,w20,w30])[q.val]!
def arrB (q : Fin 4) : List ℕ := (#[w01,w11,w21,w31])[q.val]!
def arrC (q : Fin 4) : List ℕ := (#[w02,w12,w22,w32])[q.val]!
theorem arr0_exact (q : Fin 4) : wideHalf 8 (tilt q/3) = arrA q := by
  fin_cases q
  · have he : tilt (0:Fin 4)/3 = (133/300:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (0:Fin 4)/3) = w00
    rw [he]; exact w00_exact.symm
  · have he : tilt (1:Fin 4)/3 = (12/25:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (1:Fin 4)/3) = w10
    rw [he]; exact w10_exact.symm
  · have he : tilt (2:Fin 4)/3 = (53/100:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (2:Fin 4)/3) = w20
    rw [he]; exact w20_exact.symm
  · have he : tilt (3:Fin 4)/3 = (18/25:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (3:Fin 4)/3) = w30
    rw [he]; exact w30_exact.symm
theorem arr1_exact (q : Fin 4) : wideHalf 8 (2*tilt q/3) = arrB q := by
  fin_cases q
  · have he : 2*tilt (0:Fin 4)/3 = (133/150:ℚ) := by decide +kernel
    change wideHalf 8 (2*tilt (0:Fin 4)/3) = w01
    rw [he]; exact w01_exact.symm
  · have he : 2*tilt (1:Fin 4)/3 = (24/25:ℚ) := by decide +kernel
    change wideHalf 8 (2*tilt (1:Fin 4)/3) = w11
    rw [he]; exact w11_exact.symm
  · have he : 2*tilt (2:Fin 4)/3 = (53/50:ℚ) := by decide +kernel
    change wideHalf 8 (2*tilt (2:Fin 4)/3) = w21
    rw [he]; exact w21_exact.symm
  · have he : 2*tilt (3:Fin 4)/3 = (36/25:ℚ) := by decide +kernel
    change wideHalf 8 (2*tilt (3:Fin 4)/3) = w31
    rw [he]; exact w31_exact.symm
theorem arr2_exact (q : Fin 4) : wideHalf 8 (tilt q) = arrC q := by
  fin_cases q
  · have he : tilt (0:Fin 4) = (133/100:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (0:Fin 4)) = w02
    rw [he]; exact w02_exact.symm
  · have he : tilt (1:Fin 4) = (36/25:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (1:Fin 4)) = w12
    rw [he]; exact w12_exact.symm
  · have he : tilt (2:Fin 4) = (159/100:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (2:Fin 4)) = w22
    rw [he]; exact w22_exact.symm
  · have he : tilt (3:Fin 4) = (54/25:ℚ) := by decide +kernel
    change wideHalf 8 (tilt (3:Fin 4)) = w32
    rw [he]; exact w32_exact.symm

theorem numeric (q : Fin 4) :
    total 71 27 35 38 (arrA q) (arrB q) (arrC q) ≤ num 71 q := by
  fin_cases q
  · change total 71 27 35 38 w00 w01 w02 ≤ num 71 (0:Fin 4)
    rw [total_0_71]; decide +kernel
  · change total 71 27 35 38 w10 w11 w12 ≤ num 71 (1:Fin 4)
    rw [total_1_71]; decide +kernel
  · change total 71 27 35 38 w20 w21 w22 ≤ num 71 (2:Fin 4)
    rw [total_2_71]; decide +kernel
  · change total 71 27 35 38 w30 w31 w32 ≤ num 71 (3:Fin 4)
    rw [total_3_71]; decide +kernel

theorem actual_slab71 {N : ℕ} {p : Record × Item} {a₀ : Cap} {i : Fin 104}
    (b : CertifiedCase i) (j : ℕ) (q : Fin 4)
    (hSl : slab N=71) (hA : a₀.L<76) (hcap : lookupCap p.1.cell=some a₀)
    (hL : 0≤exactDelta p.2 N/(N:ℝ)) (hL' : exactDelta p.2 N/(N:ℝ)≤1)
    (hs : ScalarOK b 71 j q) :
    (volume (domain N p ∩ directionBad N b.layers[j]! 0)).toReal ≤
      (b.eps[j]!:ℝ)*probabilityWeight 0 := by
  have hb : bits a₀.L=35 := by simp [bits,hA]
  have hk : count a₀.L-1=38 := by simp [count,hA]
  apply actual_of_number (p:=p) b j q (by omega) hcap (by rw [hb]; decide) hL hL'
    (by simpa only [hSl] using hs) (arrA q) (arrB q) (arrC q) (arr0_exact q) (arr1_exact q) (arr2_exact q)
  rw [hSl,hb,hk]
  exact numeric q

#print axioms actual_slab71
end GBLinnikShortQ0Slab71

