import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_36 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 36).take 1) [] = true := by decide +kernel
private theorem c_37 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 37).take 1) [] = true := by decide +kernel
private theorem c_38 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 38).take 1) [] = true := by decide +kernel
private theorem c_39 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 39).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_09_ok : ∀ c ∈ (chunk16.certs.drop 36).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 36 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_36) (list_take_mem_split 37 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_37) (list_take_mem_split 38 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_38) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_39))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
