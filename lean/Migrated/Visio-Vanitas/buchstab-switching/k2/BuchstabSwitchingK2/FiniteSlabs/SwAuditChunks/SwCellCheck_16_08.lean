import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 32).take 1) [] = true := by decide +kernel
private theorem c_33 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 33).take 1) [] = true := by decide +kernel
private theorem c_34 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 34).take 1) [] = true := by decide +kernel
private theorem c_35 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 35).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_08_ok : ∀ c ∈ (chunk16.certs.drop 32).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 32 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_32) (list_take_mem_split 33 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_33) (list_take_mem_split 34 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_34) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_35))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
