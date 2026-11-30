import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_24 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 24).take 1) [] = true := by decide +kernel
private theorem c_25 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 25).take 1) [] = true := by decide +kernel
private theorem c_26 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 26).take 1) [] = true := by decide +kernel
private theorem c_27 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 27).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_06_ok : ∀ c ∈ (chunk14.certs.drop 24).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 24 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_24) (list_take_mem_split 25 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_25) (list_take_mem_split 26 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_26) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_27))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
