import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_64 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 64).take 1) [] = true := by decide +kernel
private theorem c_65 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 65).take 1) [] = true := by decide +kernel
private theorem c_66 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 66).take 1) [] = true := by decide +kernel
private theorem c_67 : checkCellSlice inv128Val 15 4 4 ((chunk15.certs.drop 67).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_16_ok : ∀ c ∈ (chunk15.certs.drop 64).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 64 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_64) (list_take_mem_split 65 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_65) (list_take_mem_split 66 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_66) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_67))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
