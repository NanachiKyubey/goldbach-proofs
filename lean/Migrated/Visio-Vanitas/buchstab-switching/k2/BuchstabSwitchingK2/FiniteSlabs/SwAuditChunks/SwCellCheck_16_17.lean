import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_68 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 68).take 1) [] = true := by decide +kernel
private theorem c_69 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 69).take 1) [] = true := by decide +kernel
private theorem c_70 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 70).take 1) [] = true := by decide +kernel
private theorem c_71 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 71).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_17_ok : ∀ c ∈ (chunk16.certs.drop 68).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 68 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_68) (list_take_mem_split 69 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_69) (list_take_mem_split 70 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_70) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_71))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
