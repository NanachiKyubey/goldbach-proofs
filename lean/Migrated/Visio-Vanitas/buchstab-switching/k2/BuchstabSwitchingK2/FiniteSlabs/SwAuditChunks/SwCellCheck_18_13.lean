import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_13 : checkCellSlice inv128Val 18 1 16 ((chunk18.certs.drop 13).take 1) [] = true := by decide +kernel

theorem swCellCheck_18_13_ok : ∀ c ∈ (chunk18.certs.drop 13).take 1, CellCheckValid inv128Val 18 c :=
  (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ c_13)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
