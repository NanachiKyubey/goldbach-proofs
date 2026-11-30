import GBLinnikShortQ4Bounds
import GBLinnikShortQ4Prefix00
import GBLinnikShortQ4Prefix01
import GBLinnikShortQ4Prefix10
import GBLinnikShortQ4Prefix11
import GBLinnikShortQ4Prefix20
import GBLinnikShortQ4Prefix21

open Set MeasureTheory
namespace GBLinnikShortQ4
open GBLinnikShortQ4Core GBLinnikShortQ4Weights GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikShortDirection

set_option maxRecDepth 10000 in
theorem numeric (L : ℕ) (lo : 71≤L) (hi : L≤85) (q : Fin 3) :
    (q.val≠2 ∨ L<77) → fastMoment L (padBits L) (padCount L) (weight q) ≤ momentCap L q * scale * scale := by
  interval_cases L <;> fin_cases q
  · intro h; exact Prefix00.check (0:Fin 5)
  · intro h; exact Prefix10.check (0:Fin 5)
  · intro h; exact Prefix20.check (0:Fin 5)
  · intro h; exact Prefix00.check (1:Fin 5)
  · intro h; exact Prefix10.check (1:Fin 5)
  · intro h; exact Prefix20.check (1:Fin 5)
  · intro h; exact Prefix00.check (2:Fin 5)
  · intro h; exact Prefix10.check (2:Fin 5)
  · intro h; exact Prefix20.check (2:Fin 5)
  · intro h; exact Prefix00.check (3:Fin 5)
  · intro h; exact Prefix10.check (3:Fin 5)
  · intro h; exact Prefix20.check (3:Fin 5)
  · intro h; exact Prefix00.check (4:Fin 5)
  · intro h; exact Prefix10.check (4:Fin 5)
  · intro h; exact Prefix20.check (4:Fin 5)
  · intro h; exact Prefix01.check (0:Fin 10)
  · intro h; exact Prefix11.check (0:Fin 10)
  · intro h; exact Prefix21.check (0:Fin 1)
  · intro h; exact Prefix01.check (1:Fin 10)
  · intro h; exact Prefix11.check (1:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (2:Fin 10)
  · intro h; exact Prefix11.check (2:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (3:Fin 10)
  · intro h; exact Prefix11.check (3:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (4:Fin 10)
  · intro h; exact Prefix11.check (4:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (5:Fin 10)
  · intro h; exact Prefix11.check (5:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (6:Fin 10)
  · intro h; exact Prefix11.check (6:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (7:Fin 10)
  · intro h; exact Prefix11.check (7:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (8:Fin 10)
  · intro h; exact Prefix11.check (8:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega
  · intro h; exact Prefix01.check (9:Fin 10)
  · intro h; exact Prefix11.check (9:Fin 10)
  · intro h; rcases h with h|h; exact (h rfl).elim; omega

theorem actual_short {N : ℕ} {c : Cell} (hc : admissibleCell N c) (hL : slab N≤85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 4)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 4 := actual_short_of_numeric numeric hc hL j hj


end GBLinnikShortQ4

#print axioms GBLinnikShortQ4.actual_short
