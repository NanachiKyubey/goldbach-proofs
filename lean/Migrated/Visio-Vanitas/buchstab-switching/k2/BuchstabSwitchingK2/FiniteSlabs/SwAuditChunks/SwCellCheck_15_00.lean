import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 0).take 1) [] = true := by decide +kernel
private theorem c_1 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 1).take 1) [] = true := by decide +kernel
private theorem c_2 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 2).take 1) [] = true := by decide +kernel
private theorem c_3 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 3).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_00_ok : ∀ c ∈ (chunk15.certs.drop 0).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 0 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_2) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
