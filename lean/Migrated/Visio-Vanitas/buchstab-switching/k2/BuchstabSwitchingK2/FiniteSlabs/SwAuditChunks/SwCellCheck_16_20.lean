import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_80 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 80).take 1) [] = true := by decide +kernel
private theorem c_81 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 81).take 1) [] = true := by decide +kernel
private theorem c_82 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 82).take 1) [] = true := by decide +kernel
private theorem c_83 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 83).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_20_ok : ∀ c ∈ (chunk16.certs.drop 80).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 80 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_80) (list_take_mem_split 81 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_81) (list_take_mem_split 82 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_82) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_83))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
