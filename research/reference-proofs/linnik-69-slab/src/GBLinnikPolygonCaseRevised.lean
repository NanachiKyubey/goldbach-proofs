import GBLinnikPolygonCase
import GBLinnikMinorRationalOddFrozen
import GBLinnikRevisedBudget

open MeasureTheory Set
namespace GBLinnikPolygon.Batch
open GBLinnikTableArithmetic GBLinnikSlabs GBLinnikFrozenAssembly GBLinnikPaperInterface
open GBLinnikMajorAnalyticCompactPrimePower GBLinnikMinorRationalCaps
open GBLinnikRevisedBudget GBLinnikMajorAnalyticCompletedZeros

set_option maxHeartbeats 0 in
theorem CertifiedCase.revised_minor {i : Fin 104} (b : CertifiedCase i)
    (hGRH : rightNonvanishing) {N : ℕ} (hN : baseN < N) (hL : 4 ≤ slab N) (hsl : slab N ≤ 139)
    {r : Row} (hr : r ∈ rows) (hlo : r.lo ≤ N) (hhi : N ≤ r.hi)
    (hCoeff : (r.oldS2 : ℚ) ≤ b.S₂)
    (M : Set ℝ) (hM : MeasurableSet M)
    (hMmaj : LinnikMajorIndex.major r.q ((r.D:ℝ)/(N:ℝ)) ⊆ M)
    (p : Record × GBLinnikMajorAnalyticCompactEndpointCaps.Item)
    (hp : p.1 = manuscriptTable[i.val]!)
    (hdir : ∀ j < b.layers.size, ∀ q : Fin 28,
      (volume ((Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)) \ M) ∩
        directionBad N b.layers[j]! q)).toReal ≤ (b.eps[j]!:ℝ) * probabilityWeight q) :
    let P := Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)) \ M;
    -(((revise p).cutoff : ℝ) * ∫ t in P, OddPeriod.A (oddPrime N) N t) -
      2*E2 N * ((revise p).exceptionalMinor : ℝ) ≤
      ∫ t in P, (GBLinnikOddCirclePeriod.f N (revise p).degree t).re := by
  let K : ℚ := (3*(N:ℚ)/4)*(8000/7576)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hE := twoE2_eq hN
  have hEp : 0 < 2*E2 N := by
    rw [hE]
    have hn : 0 < N := Nat.zero_lt_of_lt hN
    positivity
  have hKs : (K:ℝ) = 2*E2 N * ((8000/7576 : ℚ)^2 : ℚ) := by rw [hE]; unfold K; push_cast; ring
  have hSup : ∀ t ∈ Ioc (-((r.D:ℝ)/(N:ℝ))) (1-(r.D:ℝ)/(N:ℝ)) \ M,
      ‖oddPrime N t‖^2 ≤ (K:ℝ)*(b.S₂:ℝ) := by
    intro t ht
    have h := odd_prime_minor_row_frozen hGRH hN hsl hr hlo hhi ht.1
      (fun hmem => ht.2 (hMmaj hmem))
    have hh := (div_le_iff₀ hEp).mp h
    rw [hKs]
    have hpQ := mul_le_mul_of_nonneg_left hCoeff
      (show (0:ℚ) ≤ (8000/7576)^2 by positivity)
    have hpR := (Rat.cast_le (K:=ℝ)).mpr hpQ
    push_cast at hpR hh ⊢
    exact hh.trans (by
      calc
        _ = (2*E2 N)*((8000/7576:ℝ)^2*(r.oldS2:ℝ)) := by ring
        _ ≤ (2*E2 N)*((8000/7576:ℝ)^2*(b.S₂:ℝ)) := mul_le_mul_of_nonneg_left hpR hEp.le
        _ = _ := by ring)
  have h := b.odd_minor N hL (r.D/N:ℝ) M hM K hK hSup hdir
  rw [← hp,hKs] at h
  have hscale : (0.80/0.7576:ℚ) = 8000/7576 := by norm_num
  simpa only [revise,hscale,Rat.cast_mul,mul_assoc] using h
end GBLinnikPolygon.Batch
#print axioms GBLinnikPolygon.Batch.CertifiedCase.revised_minor
