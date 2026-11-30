import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 0).take 1) [] = true := by decide +kernel
private theorem c_1 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 1).take 1) [] = true := by decide +kernel
private theorem c_2 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 2).take 1) [] = true := by decide +kernel
private theorem c_3 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 3).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_00_ok : ∀ c ∈ (chunk16.certs.drop 0).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 0 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_2) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
