import GBLinnikShortQ1Weight3Chunk0
import GBLinnikShortQ1Weight3Chunk1
import GBLinnikShortQ1Weight3Chunk2
import GBLinnikShortQ1Weight3Chunk3
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
theorem w3_checked : (List.range 1024).map (octantWeightUsing a b (tiltOf (3:Fin 4)/3) 128 T) = w3 := by
  apply weight_of_blocks (by decide +kernel)
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact w3b0
  · exact w3b1
  · exact w3b2
  · exact w3b3
  · exact w3b4
  · exact w3b5
  · exact w3b6
  · exact w3b7
  · exact w3b8
  · exact w3b9
  · exact w3b10
  · exact w3b11
  · exact w3b12
  · exact w3b13
  · exact w3b14
  · exact w3b15
end GBLinnikShortQ1Weights
