import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_12 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 12).take 1) [] = true := by decide +kernel
private theorem c_13 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 13).take 1) [] = true := by decide +kernel
private theorem c_14 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 14).take 1) [] = true := by decide +kernel
private theorem c_15 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 15).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_03_ok : ∀ c ∈ (chunk14.certs.drop 12).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 12 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_12) (list_take_mem_split 13 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_13) (list_take_mem_split 14 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_14) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_15))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
