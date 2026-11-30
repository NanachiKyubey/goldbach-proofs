import GBLinnikDir6ShortQuickNat71_0
import GBLinnikDir6ShortQuickNat71_1
import GBLinnikDir6ShortQuickNat71_2
import GBLinnikDir6ShortQuickNat71_3
import GBLinnikDir6ShortQuickNat71_4
import GBLinnikDir6ShortQuickNat71_5
import GBLinnikDir6ShortQuickNat72_0
import GBLinnikDir6ShortQuickNat72_1
import GBLinnikDir6ShortQuickNat72_2
import GBLinnikDir6ShortQuickNat72_3
import GBLinnikDir6ShortQuickNat73_0
import GBLinnikDir6ShortQuickNat73_1
import GBLinnikDir6ShortQuickNat73_2
import GBLinnikDir6ShortQuickNat73_3
import GBLinnikDir6ShortQuickNat74_0
import GBLinnikDir6ShortQuickNat74_1
import GBLinnikDir6ShortQuickNat74_2
import GBLinnikDir6ShortQuickNat74_3
import GBLinnikDir6ShortQuickNat75_0
import GBLinnikDir6ShortQuickNat75_1
import GBLinnikDir6ShortQuickNat76_0
import GBLinnikDir6ShortQuickNat76_1
import GBLinnikDir6ShortQuickNat77_0
import GBLinnikDir6ShortQuickNat77_1
import GBLinnikDir6ShortQuickNat78_0
import GBLinnikDir6ShortQuickNat78_1
import GBLinnikDir6ShortQuickNat79_0
import GBLinnikDir6ShortQuickNat79_1
import GBLinnikDir6ShortQuickNat80_0
import GBLinnikDir6ShortQuickNat80_1
import GBLinnikDir6ShortQuickNat81_0
import GBLinnikDir6ShortQuickNat81_1
import GBLinnikDir6ShortQuickNat82_0
import GBLinnikDir6ShortQuickNat82_1
import GBLinnikDir6ShortQuickNat83_0
import GBLinnikDir6ShortQuickNat83_1
import GBLinnikDir6ShortQuickNat84_0
import GBLinnikDir6ShortQuickNat84_1
import GBLinnikDir6ShortQuickNat85_0
import GBLinnikDir6ShortQuickNat85_1
import GBLinnikDir6ShortNumeric
import GBLinnikDir6ShortClassifierFast
open Set MeasureTheory
namespace GBLinnikDir6ShortCore
open GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikShortDirection
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTransfer
open GBLinnikMajorAnalyticCompactEndpointCaps GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cover (i : Fin 40) (j : Fin 24) : ∃ q : Fin 4,
    FastScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) ∧
      0<momentCap (shortL i) q := by
  fin_cases i
  · exact ⟨_,quickNat71_0 j⟩
  · exact ⟨_,quickNat71_1 j⟩
  · exact ⟨_,quickNat71_2 j⟩
  · exact ⟨_,quickNat71_3 j⟩
  · exact ⟨_,quickNat71_4 j⟩
  · exact ⟨_,quickNat71_5 j⟩
  · exact ⟨_,quickNat72_0 j⟩
  · exact ⟨_,quickNat72_1 j⟩
  · exact ⟨_,quickNat72_2 j⟩
  · exact ⟨_,quickNat72_3 j⟩
  · exact ⟨_,quickNat73_0 j⟩
  · exact ⟨_,quickNat73_1 j⟩
  · exact ⟨_,quickNat73_2 j⟩
  · exact ⟨_,quickNat73_3 j⟩
  · exact ⟨_,quickNat74_0 j⟩
  · exact ⟨_,quickNat74_1 j⟩
  · exact ⟨_,quickNat74_2 j⟩
  · exact ⟨_,quickNat74_3 j⟩
  · exact ⟨_,quickNat75_0 j⟩
  · exact ⟨_,quickNat75_1 j⟩
  · exact ⟨_,quickNat76_0 j⟩
  · exact ⟨_,quickNat76_1 j⟩
  · exact ⟨_,quickNat77_0 j⟩
  · exact ⟨_,quickNat77_1 j⟩
  · exact ⟨_,quickNat78_0 j⟩
  · exact ⟨_,quickNat78_1 j⟩
  · exact ⟨_,quickNat79_0 j⟩
  · exact ⟨_,quickNat79_1 j⟩
  · exact ⟨_,quickNat80_0 j⟩
  · exact ⟨_,quickNat80_1 j⟩
  · exact ⟨_,quickNat81_0 j⟩
  · exact ⟨_,quickNat81_1 j⟩
  · exact ⟨_,quickNat82_0 j⟩
  · exact ⟨_,quickNat82_1 j⟩
  · exact ⟨_,quickNat83_0 j⟩
  · exact ⟨_,quickNat83_1 j⟩
  · exact ⟨_,quickNat84_0 j⟩
  · exact ⟨_,quickNat84_1 j⟩
  · exact ⟨_,quickNat85_0 j⟩
  · exact ⟨_,quickNat85_1 j⟩

theorem actual_short {N : ℕ} {c : Cell} (hc : admissibleCell N c) (hL : slab N≤85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! dir)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight dir := by
  apply actual_classifier_used_fast N c hc hL momentCap cover _ j hj
  intro z v i j q hlo hhi hCap hvl hδ hδ1 hscalar hUsed
  apply probability_fast (padBits (slab N)) (padCount (slab N)) q (momentCap (slab N) q)
    (by unfold padBits; split <;> decide) (by omega) hCap
    (by rw [hvl,padBits_exact]) (by rw [hvl]; exact padCount_ok _)
    hδ hδ1 (weight q) (certifiedAt i) j (weight_len q) (weight_cap q) _ hscalar
  exact moment_of_fast (weight_len q) (numeric _ hlo hhi q hUsed)

#print axioms actual_short
end GBLinnikDir6ShortCore
