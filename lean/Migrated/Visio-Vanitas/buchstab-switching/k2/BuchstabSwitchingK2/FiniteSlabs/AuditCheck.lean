import BuchstabSwitchingK2.FiniteSlabs.CoverAll
import BuchstabSwitchingK2.FiniteSlabs.GridInterval
import BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree
import BuchstabSwitchingK2.FiniteSlabs.RosserBinDP
import BuchstabSwitchingK2.FiniteSlabs.FoldedHead

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# End-to-End Axiom & Soundness Audit (`AuditCheck.lean`)

Imports all 5 core mathematical soundness modules AND the complete `[4283/100, 922]`
verified cover (`CoverAll.lean`), printing `#print axioms` on every foundational theorem
to confirm:
- **ZERO `sorryAx`**
- **ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`0` `native_decide`)**
- **ZERO custom axioms** (only standard `[propext, Classical.choice, Quot.sound]`, and
  `cover_42p83_to_922_valid` uses **ZERO axioms at all**!).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

#print axioms cover_42p83_to_922_valid
#print axioms SciHi.mul_mem
#print axioms SciHi.toScaleHi_mem
#print axioms exp_42p83_lt_4e18
#print axioms ten_pow_400_lt_exp_922
#print axioms log_ge_42p83_of_ge_4e18
#print axioms log_le_922_of_le_1e400
#print axioms OddStoppingTree.indicator_le_evalTree
#print axioms OddStoppingTree.abs_evalTree_le_treeExactMaxWeight
#print axioms OddStoppingTree.normalizedTreeGap_mono
#print axioms rosser_sandwich
#print axioms rosserExpectedGap_le_one_and_deletion_mono
#print axioms primitive_moment_real_step
#print axioms iterate_folded_deletions

end BuchstabSwitchingK2.FiniteSlabs
