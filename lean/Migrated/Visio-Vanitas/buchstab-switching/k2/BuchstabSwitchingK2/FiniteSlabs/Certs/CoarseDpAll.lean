import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp4
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp8
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseDp32

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseDpTrajs : List CoarseDpGridTraj := [coarseDpTraj_4, coarseDpTraj_8, coarseDpTraj_16, coarseDpTraj_32]

theorem coarseDpTrajs_valid : ∀ t ∈ coarseDpTrajs, CoarseDpGridTrajValid coarseSharedGrids t := by
  intro t ht
  simp only [coarseDpTrajs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact coarseDpTraj_4_valid
  · exact coarseDpTraj_8_valid
  · exact coarseDpTraj_16_valid
  · exact coarseDpTraj_32_valid

end BuchstabSwitchingK2.FiniteSlabs
