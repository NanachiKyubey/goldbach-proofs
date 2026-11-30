import GBLinnikShortQ3ClassifierUsed
import GBLinnikShortQ3Real
import GBLinnikShortQ3Fast
import GBLinnikShortQ3W0
import GBLinnikShortQ3W1
import GBLinnikShortQ3W2
import GBLinnikShortQ3Used

open Set MeasureTheory
namespace GBLinnikShortQ3
open GBLinnikShortQ3Core GBLinnikShortQ3Weights GBLinnikSlabs GBLinnikPolygon.Batch
open GBLinnikGateFree GBLinnikActualGuardTransport GBLinnikDyadicPaddedCaps GBLinnikDyadicFinalCharge
open GBLinnikTable GBLinnikTableArithmetic GBLinnikTableInterface
open GBLinnikMajorAnalyticCompactRowsCharge GBLinnikRootPolygonBridge GBLinnikShortDirection

def weight (q : Fin 3) : List ℕ := #[GBLinnikShortQ3Weights.w0,GBLinnikShortQ3Weights.w1,GBLinnikShortQ3Weights.w2][q.val]!

theorem weight_len (q : Fin 3) : (weight q).length=2048 := by
  fin_cases q
  · exact W_len w0_checked
  · exact W_len w1_checked
  · exact W_len w2_checked

theorem weight_cap (q : Fin 3) : cap 10 a b (tiltOf q/3) (weight q) := by
  apply W_cap
  fin_cases q
  · exact w0_checked
  · exact w1_checked
  · exact w2_checked

theorem cover (i : Fin 40) (j : Fin 24) : ∃ q : Fin 3,
    ScalarOK (certifiedAt (shortIndex i)) (shortL i) j.val q (momentCap (shortL i) q) ∧ (q.val≠2 ∨ shortL i<76) := by
  fin_cases i
  · exact ⟨_,scalar71_0 j,used71_0 j⟩
  · exact ⟨_,scalar71_1 j,used71_1 j⟩
  · exact ⟨_,scalar71_2 j,used71_2 j⟩
  · exact ⟨_,scalar71_3 j,used71_3 j⟩
  · exact ⟨_,scalar71_4 j,used71_4 j⟩
  · exact ⟨_,scalar71_5 j,used71_5 j⟩
  · exact ⟨_,scalar72_0 j,used72_0 j⟩
  · exact ⟨_,scalar72_1 j,used72_1 j⟩
  · exact ⟨_,scalar72_2 j,used72_2 j⟩
  · exact ⟨_,scalar72_3 j,used72_3 j⟩
  · exact ⟨_,scalar73_0 j,used73_0 j⟩
  · exact ⟨_,scalar73_1 j,used73_1 j⟩
  · exact ⟨_,scalar73_2 j,used73_2 j⟩
  · exact ⟨_,scalar73_3 j,used73_3 j⟩
  · exact ⟨_,scalar74_0 j,used74_0 j⟩
  · exact ⟨_,scalar74_1 j,used74_1 j⟩
  · exact ⟨_,scalar74_2 j,used74_2 j⟩
  · exact ⟨_,scalar74_3 j,used74_3 j⟩
  · exact ⟨_,scalar75_0 j,used75_0 j⟩
  · exact ⟨_,scalar75_1 j,used75_1 j⟩
  · exact ⟨_,scalar76_0 j,used76_0 j⟩
  · exact ⟨_,scalar76_1 j,used76_1 j⟩
  · exact ⟨_,scalar77_0 j,used77_0 j⟩
  · exact ⟨_,scalar77_1 j,used77_1 j⟩
  · exact ⟨_,scalar78_0 j,used78_0 j⟩
  · exact ⟨_,scalar78_1 j,used78_1 j⟩
  · exact ⟨_,scalar79_0 j,used79_0 j⟩
  · exact ⟨_,scalar79_1 j,used79_1 j⟩
  · exact ⟨_,scalar80_0 j,used80_0 j⟩
  · exact ⟨_,scalar80_1 j,used80_1 j⟩
  · exact ⟨_,scalar81_0 j,used81_0 j⟩
  · exact ⟨_,scalar81_1 j,used81_1 j⟩
  · exact ⟨_,scalar82_0 j,used82_0 j⟩
  · exact ⟨_,scalar82_1 j,used82_1 j⟩
  · exact ⟨_,scalar83_0 j,used83_0 j⟩
  · exact ⟨_,scalar83_1 j,used83_1 j⟩
  · exact ⟨_,scalar84_0 j,used84_0 j⟩
  · exact ⟨_,scalar84_1 j,used84_1 j⟩
  · exact ⟨_,scalar85_0 j,used85_0 j⟩
  · exact ⟨_,scalar85_1 j,used85_1 j⟩

theorem actual_short_of_numeric
    (numeric : ∀ (L : ℕ), 71≤L → L≤85 → ∀ q : Fin 3, (q.val≠2 ∨ L<76) →
      fastMoment L (padBits L) (padCount L) (weight q) ≤ momentCap L q * scale * scale)
    {N : ℕ} {c : Cell} (hc : admissibleCell N c) (hL : slab N≤85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let z := archiveIndex c hc.1
    (volume (domain N (pairAt z) ∩ directionBad N (certifiedAt z).layers[j]! 3)).toReal ≤
      ((certifiedAt z).eps[j]!:ℝ)*probabilityWeight 3 := by
  apply actual_classifier_used N c hc hL momentCap cover _ j hj
  intro z v i j q hlo hhi hCap hvl hδ hδ1 hscalar hUsed
  apply probability_real (padBits (slab N)) (padCount (slab N)) q (momentCap (slab N) q)
    (by unfold padBits; split <;> decide) (by omega) hCap
    (by rw [hvl,padBits_exact]) (by rw [hvl]; exact padCount_ok _)
    hδ hδ1 (weight q) (certifiedAt i) j (weight_len q) (weight_cap q) _ hscalar
  exact moment_of_fast (weight_len q) (numeric _ hlo hhi q hUsed)


end GBLinnikShortQ3
