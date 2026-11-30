import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_8 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 8).take 1) [] = true := by decide +kernel
private theorem c_9 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 9).take 1) [] = true := by decide +kernel
private theorem c_10 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 10).take 1) [] = true := by decide +kernel
private theorem c_11 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 11).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_02_ok : ∀ c ∈ (chunk15.certs.drop 8).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 8 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_8) (list_take_mem_split 9 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_9) (list_take_mem_split 10 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_10) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_11))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
