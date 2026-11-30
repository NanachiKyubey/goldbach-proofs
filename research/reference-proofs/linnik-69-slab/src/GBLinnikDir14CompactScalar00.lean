import GBLinnikDir14CompactCore
namespace GBLinnikDir14.Compact
open GBLinnikDir14
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem scalarBlock00 (i : Fin 4) :
    allGood ⟨0+i.val,by omega⟩ ∧ allCovered ⟨0+i.val,by omega⟩ := by
  have h : ∀ j : Fin 4, allGood ⟨0+j.val,by omega⟩ ∧ allCovered ⟨0+j.val,by omega⟩ :=
    by decide +kernel
  exact h i
end GBLinnikDir14.Compact
