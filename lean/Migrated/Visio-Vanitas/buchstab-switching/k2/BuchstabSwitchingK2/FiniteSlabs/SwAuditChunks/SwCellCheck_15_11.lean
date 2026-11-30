import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_44 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 44).take 1) [] = true := by decide +kernel
private theorem c_45 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 45).take 1) [] = true := by decide +kernel
private theorem c_46 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 46).take 1) [] = true := by decide +kernel
private theorem c_47 : checkCellSlice inv128Val 15 8 8 ((chunk15.certs.drop 47).take 1) [] = true := by decide +kernel

theorem swCellCheck_15_11_ok : ∀ c ∈ (chunk15.certs.drop 44).take 4, CellCheckValid inv128Val 15 c :=
  (list_take_mem_split 44 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_46) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_47))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
