import GBLinnikShortQ1Real
import GBLinnikShortQ1Fast
import GBLinnikShortQ1Scalar
import GBLinnikShortQ1Classifier
import GBLinnikShortGateFreeCommon

namespace GBLinnikShortQ1Core
open GBLinnikShortDirection GBLinnikPolygon.Batch
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem scalarCover (i : Fin 40) (j : Fin 24) : ∃ q : Fin 4,
    ScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) ∧ selected (shortL i) q := by
  fin_cases i
  · exact ⟨_, scalar71_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_0[k.val]!)) j⟩
  · exact ⟨_, scalar71_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_1[k.val]!)) j⟩
  · exact ⟨_, scalar71_2 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_2[k.val]!)) j⟩
  · exact ⟨_, scalar71_3 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_3[k.val]!)) j⟩
  · exact ⟨_, scalar71_4 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_4[k.val]!)) j⟩
  · exact ⟨_, scalar71_5 j, (by decide +kernel :
      ∀ k : Fin 24, selected 71 (pick71_5[k.val]!)) j⟩
  · exact ⟨_, scalar72_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 72 (pick72_0[k.val]!)) j⟩
  · exact ⟨_, scalar72_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 72 (pick72_1[k.val]!)) j⟩
  · exact ⟨_, scalar72_2 j, (by decide +kernel :
      ∀ k : Fin 24, selected 72 (pick72_2[k.val]!)) j⟩
  · exact ⟨_, scalar72_3 j, (by decide +kernel :
      ∀ k : Fin 24, selected 72 (pick72_3[k.val]!)) j⟩
  · exact ⟨_, scalar73_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 73 (pick73_0[k.val]!)) j⟩
  · exact ⟨_, scalar73_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 73 (pick73_1[k.val]!)) j⟩
  · exact ⟨_, scalar73_2 j, (by decide +kernel :
      ∀ k : Fin 24, selected 73 (pick73_2[k.val]!)) j⟩
  · exact ⟨_, scalar73_3 j, (by decide +kernel :
      ∀ k : Fin 24, selected 73 (pick73_3[k.val]!)) j⟩
  · exact ⟨_, scalar74_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 74 (pick74_0[k.val]!)) j⟩
  · exact ⟨_, scalar74_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 74 (pick74_1[k.val]!)) j⟩
  · exact ⟨_, scalar74_2 j, (by decide +kernel :
      ∀ k : Fin 24, selected 74 (pick74_2[k.val]!)) j⟩
  · exact ⟨_, scalar74_3 j, (by decide +kernel :
      ∀ k : Fin 24, selected 74 (pick74_3[k.val]!)) j⟩
  · exact ⟨_, scalar75_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 75 (pick75_0[k.val]!)) j⟩
  · exact ⟨_, scalar75_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 75 (pick75_1[k.val]!)) j⟩
  · exact ⟨_, scalar76_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 76 (pick76_0[k.val]!)) j⟩
  · exact ⟨_, scalar76_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 76 (pick76_1[k.val]!)) j⟩
  · exact ⟨_, scalar77_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 77 (pick77_0[k.val]!)) j⟩
  · exact ⟨_, scalar77_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 77 (pick77_1[k.val]!)) j⟩
  · exact ⟨_, scalar78_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 78 (pick78_0[k.val]!)) j⟩
  · exact ⟨_, scalar78_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 78 (pick78_1[k.val]!)) j⟩
  · exact ⟨_, scalar79_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 79 (pick79_0[k.val]!)) j⟩
  · exact ⟨_, scalar79_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 79 (pick79_1[k.val]!)) j⟩
  · exact ⟨_, scalar80_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 80 (pick80_0[k.val]!)) j⟩
  · exact ⟨_, scalar80_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 80 (pick80_1[k.val]!)) j⟩
  · exact ⟨_, scalar81_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 81 (pick81_0[k.val]!)) j⟩
  · exact ⟨_, scalar81_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 81 (pick81_1[k.val]!)) j⟩
  · exact ⟨_, scalar82_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 82 (pick82_0[k.val]!)) j⟩
  · exact ⟨_, scalar82_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 82 (pick82_1[k.val]!)) j⟩
  · exact ⟨_, scalar83_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 83 (pick83_0[k.val]!)) j⟩
  · exact ⟨_, scalar83_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 83 (pick83_1[k.val]!)) j⟩
  · exact ⟨_, scalar84_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 84 (pick84_0[k.val]!)) j⟩
  · exact ⟨_, scalar84_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 84 (pick84_1[k.val]!)) j⟩
  · exact ⟨_, scalar85_0 j, (by decide +kernel :
      ∀ k : Fin 24, selected 85 (pick85_0[k.val]!)) j⟩
  · exact ⟨_, scalar85_1 j, (by decide +kernel :
      ∀ k : Fin 24, selected 85 (pick85_1[k.val]!)) j⟩
end GBLinnikShortQ1Core

namespace GBLinnikShortQ1Core
open Set MeasureTheory GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikGateFree
open GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge GBLinnikTableArithmetic
open GBLinnikTable GBLinnikTableInterface GBLinnikActualGuardTransport GBLinnikOuterActual
structure Inputs where
  weights : Fin 4→List ℕ
  size (q) : (weights q).length=1024
  capOK (q) : cap 9 a b (tiltOf q/3) (weights q)
  moments (L : ℕ) (q : Fin 4) : 71≤L → L≤85 → selected L q →
    fastMoment L (padBits L) (padCount L) (weights q) ≤ momentCap L q * scale * scale

theorem actual_short (h : Inputs) (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N ≤ 85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let a := archiveIndex c hc.1
    (volume (domain N (pairAt a) ∩ directionBad N (certifiedAt a).layers[j]! dir)).toReal ≤
      ((certifiedAt a).eps[j]!:ℝ)*probabilityWeight dir := by
  apply actual_classifier N c hc hK momentCap scalarCover _ j hj
  intro z v i j' q hL hU hCap hv hδ hδ1 hsel hSc
  let L := slab N
  have hB : 10≤padBits L := by unfold padBits; split <;> decide
  have hb : bits v.L = padBits L := by rw [hv]; exact padBits_exact L
  have hCount : padCount L < count v.L := by rw [hv]; exact padCount_ok L
  apply probability_real (padBits L) (padCount L) q (momentCap L q) hB (by omega) hCap hb hCount
    hδ hδ1 (h.weights q) (certifiedAt i) j' (h.size q) (h.capOK q)
  · exact moment_of_fast (h.size q) (h.moments L q hL hU hsel)
  · exact hSc

end GBLinnikShortQ1Core
