import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_44 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 44).take 1) [] = true := by decide +kernel
private theorem c_45 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 45).take 1) [] = true := by decide +kernel
private theorem c_46 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 46).take 1) [] = true := by decide +kernel
private theorem c_47 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 47).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_11_ok : ∀ c ∈ (chunk16.certs.drop 44).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 44 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_46) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_47))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
