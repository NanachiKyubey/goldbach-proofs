import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_72 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 72).take 1) [] = true := by decide +kernel
private theorem c_73 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 73).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_18_ok : ∀ c ∈ (chunk14.certs.drop 72).take 2, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 72 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_72) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_73))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
