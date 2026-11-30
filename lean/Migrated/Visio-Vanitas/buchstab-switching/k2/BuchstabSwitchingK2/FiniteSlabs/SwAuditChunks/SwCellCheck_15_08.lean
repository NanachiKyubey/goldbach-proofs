import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 32).take 1) [] = true := by decide +kernel
private theorem c_33 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 33).take 1) [] = true := by decide +kernel
private theorem c_34 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 34).take 1) [] = true := by decide +kernel
private theorem c_35 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 35).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_08_ok : ∀ c ∈ (chunk15.certs.drop 32).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 32 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_32) (list_take_mem_split 33 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_33) (list_take_mem_split 34 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_34) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_35))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
