import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_60 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 60).take 1) [] = true := by decide +kernel
private theorem c_61 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 61).take 1) [] = true := by decide +kernel
private theorem c_62 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 62).take 1) [] = true := by decide +kernel
private theorem c_63 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 63).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_15_ok : ∀ c ∈ (chunk15.certs.drop 60).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 60 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_60) (list_take_mem_split 61 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_61) (list_take_mem_split 62 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_62) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_63))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
