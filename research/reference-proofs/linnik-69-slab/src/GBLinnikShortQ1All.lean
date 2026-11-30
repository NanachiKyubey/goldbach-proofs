import GBLinnikShortQ1Weight0
import GBLinnikShortQ1Weight1
import GBLinnikShortQ1Weight2
import GBLinnikShortQ1Weight3
import GBLinnikShortQ1Final
import GBLinnikShortQ1Prefix00
import GBLinnikShortQ1Prefix01
import GBLinnikShortQ1Prefix10
import GBLinnikShortQ1Prefix11
import GBLinnikShortQ1Prefix20
import GBLinnikShortQ1Prefix21
import GBLinnikShortQ1Prefix30

namespace GBLinnikShortQ1Core
open GBLinnikShortQ1Weights GBLinnikGateFree
def weights (q : Fin 4) : List ℕ :=
  match q with
  | ⟨0,_⟩ => GBLinnikShortQ1Weights.w0
  | ⟨1,_⟩ => GBLinnikShortQ1Weights.w1
  | ⟨2,_⟩ => GBLinnikShortQ1Weights.w2
  | ⟨3,_⟩ => GBLinnikShortQ1Weights.w3
theorem weights_length (q : Fin 4) : (weights q).length=1024 := by
  fin_cases q
  · exact W_len w0_checked
  · exact W_len w1_checked
  · exact W_len w2_checked
  · exact W_len w3_checked
theorem weights_cap (q : Fin 4) : cap 9 a b (tiltOf q/3) (weights q) := by
  fin_cases q
  · exact W_cap (0:Fin 4) w0_checked
  · exact W_cap (1:Fin 4) w1_checked
  · exact W_cap (2:Fin 4) w2_checked
  · exact W_cap (3:Fin 4) w3_checked
theorem all_moments (L : ℕ) (q : Fin 4) (hL : 71≤L) (hU : L≤85) (hsel : selected L q) :
    fastMoment L (padBits L) (padCount L) (weights q) ≤ momentCap L q * scale * scale := by
  by_cases h0 : L<76
  · let i : Fin 5 := ⟨L-71,by omega⟩
    have hi : 71+i.val=L := by dsimp [i]; omega
    simp only [padBits,padCount,h0,ite_true]
    fin_cases q
    · have h := Prefix00.check i
      rw [hi] at h
      exact h
    · have h := Prefix10.check i
      rw [hi] at h
      exact h
    · have h := Prefix20.check i
      rw [hi] at h
      exact h
    · have h := Prefix30.check i
      rw [hi] at h
      exact h
  · let i : Fin 10 := ⟨L-76,by omega⟩
    have hi : 76+i.val=L := by dsimp [i]; omega
    simp only [padBits,padCount,h0,ite_false]
    fin_cases q
    · have h := Prefix01.check i
      rw [hi] at h
      exact h
    · have h := Prefix11.check i
      rw [hi] at h
      exact h
    · have hLate : L≤78 := by
        change L≤75 ∨ 2<2 ∨ (2=2 ∧ L≤78) at hsel
        omega
      let i' : Fin 3 := ⟨L-76,by omega⟩
      have hi' : 76+i'.val=L := by dsimp [i']; omega
      have h := Prefix21.check i'
      rw [hi'] at h
      exact h
    · exfalso
      change L≤75 ∨ 3<2 ∨ (3=2 ∧ L≤78) at hsel
      omega
def allInputs : Inputs := ⟨weights,weights_length,weights_cap,all_moments⟩

open Set MeasureTheory GBLinnikSlabs GBLinnikPolygon.Batch GBLinnikTableArithmetic
open GBLinnikActualGuardTransport GBLinnikRootPolygonBridge GBLinnikTable GBLinnikTableInterface

theorem actual_short_all (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : slab N ≤ 85)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) :
    let a := archiveIndex c hc.1
    (volume (domain N (pairAt a) ∩ directionBad N (certifiedAt a).layers[j]! dir)).toReal ≤
      ((certifiedAt a).eps[j]!:ℝ)*probabilityWeight dir :=
  actual_short allInputs N c hc hK j hj

end GBLinnikShortQ1Core

#print axioms GBLinnikShortQ1Core.actual_short_all
