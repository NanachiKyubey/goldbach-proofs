import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_72 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 72).take 1) [] = true := by decide +kernel
private theorem c_73 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 73).take 1) [] = true := by decide +kernel
private theorem c_74 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 74).take 1) [] = true := by decide +kernel
private theorem c_75 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 75).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_18_ok : ∀ c ∈ (chunk16.certs.drop 72).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 72 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_72) (list_take_mem_split 73 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_73) (list_take_mem_split 74 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_74) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_75))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
