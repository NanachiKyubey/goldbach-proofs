import GBLinnikShortQ1Weight0Chunk0
import GBLinnikShortQ1Weight0Chunk1
import GBLinnikShortQ1Weight0Chunk2
import GBLinnikShortQ1Weight0Chunk3
namespace GBLinnikShortQ1Weights
open GBLinnikShortQ1Core GBLinnikGateFree.Octant
theorem w0_checked : (List.range 1024).map (octantWeightUsing a b (tiltOf (0:Fin 4)/3) 128 T) = w0 := by
  apply weight_of_blocks (by decide +kernel)
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact w0b0
  · exact w0b1
  · exact w0b2
  · exact w0b3
  · exact w0b4
  · exact w0b5
  · exact w0b6
  · exact w0b7
  · exact w0b8
  · exact w0b9
  · exact w0b10
  · exact w0b11
  · exact w0b12
  · exact w0b13
  · exact w0b14
  · exact w0b15
end GBLinnikShortQ1Weights
