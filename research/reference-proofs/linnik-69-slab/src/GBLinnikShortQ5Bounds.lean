import GBLinnikShortQ5Real
import GBLinnikShortQ5Fast
import GBLinnikShortQ5W0
import GBLinnikShortQ5W1
import GBLinnikShortQ5W2
import GBLinnikShortQ5W3
import GBLinnikShortQ5Scalars
import GBLinnikShortQ5Classifier

open Set MeasureTheory
namespace GBLinnikShortQ5
open GBLinnikShortQ5Core GBLinnikShortQ5Weights GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikShortDirection

def weight (q : Fin 4) : List ℕ := #[GBLinnikShortQ5Weights.w0,GBLinnikShortQ5Weights.w1,GBLinnikShortQ5Weights.w2,GBLinnikShortQ5Weights.w3][q.val]!

theorem weight_len (q : Fin 4) : (weight q).length=2048 := by
  fin_cases q
  · exact W_len w0_checked
  · exact W_len w1_checked
  · exact W_len w2_checked
  · exact W_len w3_checked

theorem weight_cap (q : Fin 4) : cap 10 a b (tiltOf q/3) (weight q) := by
  apply W_cap
  fin_cases q
  · exact w0_checked
  · exact w1_checked
  · exact w2_checked
  · exact w3_checked

theorem cover (i : Fin 40) (j : Fin 24) : ∃ q : Fin 4,
    ScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) := by
  fin_cases i
  · exact ⟨_,scalar71_0 j⟩
  · exact ⟨_,scalar71_1 j⟩
  · exact ⟨_,scalar71_2 j⟩
  · exact ⟨_,scalar71_3 j⟩
  · exact ⟨_,scalar71_4 j⟩
  · exact ⟨_,scalar71_5 j⟩
  · exact ⟨_,scalar72_0 j⟩
  · exact ⟨_,scalar72_1 j⟩
  · exact ⟨_,scalar72_2 j⟩
  · exact ⟨_,scalar72_3 j⟩
  · exact ⟨_,scalar73_0 j⟩
  · exact ⟨_,scalar73_1 j⟩
  · exact ⟨_,scalar73_2 j⟩
  · exact ⟨_,scalar73_3 j⟩
  · exact ⟨_,scalar74_0 j⟩
  · exact ⟨_,scalar74_1 j⟩
  · exact ⟨_,scalar74_2 j⟩
  · exact ⟨_,scalar74_3 j⟩
  · exact ⟨_,scalar75_0 j⟩
  · exact ⟨_,scalar75_1 j⟩
  · exact ⟨_,scalar76_0 j⟩
  · exact ⟨_,scalar76_1 j⟩
  · exact ⟨_,scalar77_0 j⟩
  · exact ⟨_,scalar77_1 j⟩
  · exact ⟨_,scalar78_0 j⟩
  · exact ⟨_,scalar78_1 j⟩
  · exact ⟨_,scalar79_0 j⟩
  · exact ⟨_,scalar79_1 j⟩
  · exact ⟨_,scalar80_0 j⟩
  · exact ⟨_,scalar80_1 j⟩
  · exact ⟨_,scalar81_0 j⟩
  · exact ⟨_,scalar81_1 j⟩
  · exact ⟨_,scalar82_0 j⟩
  · exact ⟨_,scalar82_1 j⟩
  · exact ⟨_,scalar83_0 j⟩
  · exact ⟨_,scalar83_1 j⟩
  · exact ⟨_,scalar84_0 j⟩
  · exact ⟨_,scalar84_1 j⟩
  · exact ⟨_,scalar85_0 j⟩
  · exact ⟨_,scalar85_1 j⟩

theorem actual_short_of_numeric
    (numeric : ∀ (L : ℕ), 71≤L → L≤85 → ∀ q : Fin 4,
      fastMoment L (padBits L) (padCount L) (weight q) ≤ momentCap L q * scale * scale)
    {N : ℕ} {c : Cell} (hc : admissibleCell N c) (hL : slab N≤85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 5)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 5 := by
  apply actual_classifier N c hc hL momentCap cover _ j hj
  intro z v i j q hlo hhi hCap hvl hδ hδ1 hscalar
  apply probability_real (padBits (slab N)) (padCount (slab N)) q (momentCap (slab N) q)
    (by unfold padBits; split <;> decide) (by omega) hCap
    (by rw [hvl,padBits_exact]) (by rw [hvl]; exact padCount_ok _)
    hδ hδ1 (weight q) (certifiedAt i) j (weight_len q) (weight_cap q) _ hscalar
  exact moment_of_fast (weight_len q) (numeric _ hlo hhi q)


end GBLinnikShortQ5
