import GBLinnikPolygonBatchDirections
open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTableArithmetic GBLinnikSlabs GBLinnikPolygon.Shell
open GBLinnikMajorAnalyticCompactPrimePower

/-- All data from one archived cell required to bound the minor arc.
The two analytic assertions are deliberately not fields in this certificate. -/
structure CertifiedCase (i : Fin 104) where
  layers : Array Layer
  S₂ : ℚ
  eps : Array ℚ
  nonempty : 0 < layers.size
  S₂nonneg : 0 ≤ S₂
  hd : (manuscriptTable[i.val]!).degree ≤ 10
  cutoff : layers[0]!.top = (manuscriptTable[i.val]!).cutoff
  checked : ∀ j < layers.size, (layers[j]!).Checked (manuscriptTable[i.val]!).degree
  charge_le : charge layers S₂ eps ≤ (manuscriptTable[i.val]!).exceptionalMinor

def epsilonArray (s : ℕ) (a : Array ℕ) : Array ℚ :=
  a.map (fun (n : ℕ) => (n:ℚ)/(10:ℚ)^s)

theorem CertifiedCase.odd_minor {i : Fin 104} (b : CertifiedCase i) (N : ℕ)
    (hL : 4 ≤ slab N) (L : ℝ) (M : Set ℝ) (hM : MeasurableSet M) (K : ℚ) (hK : 0 ≤ K)
    (hsup : ∀ t ∈ Ioc (-L) (1-L) \ M, ‖oddPrime N t‖^2 ≤ (K:ℝ)*(b.S₂:ℝ))
    (hdir : ∀ j < b.layers.size, ∀ q : Fin 28,
      (volume ((Ioc (-L) (1-L) \ M) ∩ directionBad N b.layers[j]! q)).toReal ≤
        (b.eps[j]!:ℝ) * probabilityWeight q) :
    -(((manuscriptTable[i.val]!).cutoff : ℝ) *
      ∫ t in Ioc (-L) (1-L) \ M, OddPeriod.A (oddPrime N) N t) -
      (K:ℝ) * ((manuscriptTable[i.val]!).exceptionalMinor : ℝ) ≤
      ∫ t in Ioc (-L) (1-L) \ M,
        (GBLinnikOddCirclePeriod.f N (manuscriptTable[i.val]!).degree t).re := by
  have h := checked_odd_bound b.layers N (manuscriptTable[i.val]!).degree hL b.hd b.nonempty b.checked
    L M hM (K*b.S₂) b.eps (mul_nonneg hK b.S₂nonneg)
    (by simpa only [Rat.cast_mul] using hsup)
    (fun j hj => combine_directions N b.layers j hj L M _ (hdir j hj))
  have hc : charge b.layers (K*b.S₂) b.eps = K*charge b.layers b.S₂ b.eps := by
    unfold charge
    rw [mul_assoc]
  rw [b.cutoff,hc,Rat.cast_mul] at h
  have hb := mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr b.charge_le)
    (Rat.cast_nonneg.mpr hK : (0:ℝ) ≤ K)
  linarith
end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.CertifiedCase.odd_minor
