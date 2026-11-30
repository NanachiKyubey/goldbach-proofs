import GBLinnikGateFreeOctantTreeBlock00
import GBLinnikGateFreeOctantTreeBlock01
import GBLinnikGateFreeOctantTreeBlock02
import GBLinnikGateFreeOctantTreeBlock03
import GBLinnikGateFreeOctantTreeBlock04
import GBLinnikGateFreeOctantTreeBlock05
import GBLinnikGateFreeOctantTreeBlock06
import GBLinnikGateFreeOctantTreeBlock07
import GBLinnikGateFreeOctantTreeBlock08
import GBLinnikGateFreeOctantTreeBlock09
import GBLinnikGateFreeOctantTreeBlock10
import GBLinnikGateFreeOctantTreeBlock11
import GBLinnikGateFreeOctantTreeBlock12
import GBLinnikGateFreeOctantTreeBlock13
import GBLinnikGateFreeOctantTreeBlock14
import GBLinnikGateFreeOctantTreeBlock15
import GBLinnikGateFreeOctantTreeBlock16
namespace GBLinnikGateFree.Octant
theorem tree4096_sound : ∀ j≤512, Ttree j = baseBounds 512 j := by
  apply tree4096_of_blocks
  intro s
  have h : s.val=0 ∨ s.val=1 ∨ s.val=2 ∨ s.val=3 ∨ s.val=4 ∨ s.val=5 ∨ s.val=6 ∨ s.val=7 ∨ s.val=8 ∨ s.val=9 ∨ s.val=10 ∨ s.val=11 ∨ s.val=12 ∨ s.val=13 ∨ s.val=14 ∨ s.val=15 ∨ s.val=16 := by omega
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e]
  · exact treeBlock00
  · exact treeBlock01
  · exact treeBlock02
  · exact treeBlock03
  · exact treeBlock04
  · exact treeBlock05
  · exact treeBlock06
  · exact treeBlock07
  · exact treeBlock08
  · exact treeBlock09
  · exact treeBlock10
  · exact treeBlock11
  · exact treeBlock12
  · exact treeBlock13
  · exact treeBlock14
  · exact treeBlock15
  · exact treeBlock16
end GBLinnikGateFree.Octant
#print axioms GBLinnikGateFree.Octant.tree4096_sound
