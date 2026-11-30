import GBLinnikShortQ1Weight1Chunk0
import GBLinnikShortQ1Weight1Chunk1
import GBLinnikShortQ1Weight1Chunk2
import GBLinnikShortQ1Weight1Chunk3
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
theorem w1_checked : (List.range 1024).map (octantWeightUsing a b (tiltOf (1:Fin 4)/3) 128 T) = w1 := by
  apply weight_of_blocks (by decide +kernel)
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact w1b0
  · exact w1b1
  · exact w1b2
  · exact w1b3
  · exact w1b4
  · exact w1b5
  · exact w1b6
  · exact w1b7
  · exact w1b8
  · exact w1b9
  · exact w1b10
  · exact w1b11
  · exact w1b12
  · exact w1b13
  · exact w1b14
  · exact w1b15
end GBLinnikShortQ1Weights
