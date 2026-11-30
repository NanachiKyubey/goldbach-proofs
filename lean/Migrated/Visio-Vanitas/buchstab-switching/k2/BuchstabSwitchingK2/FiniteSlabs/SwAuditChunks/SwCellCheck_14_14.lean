import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_56 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 56).take 1) [] = true := by decide +kernel
private theorem c_57 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 57).take 1) [] = true := by decide +kernel
private theorem c_58 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 58).take 1) [] = true := by decide +kernel
private theorem c_59 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 59).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_14_ok : ∀ c ∈ (chunk14.certs.drop 56).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 56 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_56) (list_take_mem_split 57 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_57) (list_take_mem_split 58 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_58) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_59))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
