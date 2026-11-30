import GBLinnikShortQ1Weight2Chunk0
import GBLinnikShortQ1Weight2Chunk1
import GBLinnikShortQ1Weight2Chunk2
import GBLinnikShortQ1Weight2Chunk3
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
theorem w2_checked : (List.range 1024).map (octantWeightUsing a b (tiltOf (2:Fin 4)/3) 128 T) = w2 := by
  apply weight_of_blocks (by decide +kernel)
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact w2b0
  · exact w2b1
  · exact w2b2
  · exact w2b3
  · exact w2b4
  · exact w2b5
  · exact w2b6
  · exact w2b7
  · exact w2b8
  · exact w2b9
  · exact w2b10
  · exact w2b11
  · exact w2b12
  · exact w2b13
  · exact w2b14
  · exact w2b15
end GBLinnikShortQ1Weights
