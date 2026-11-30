import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_80 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 80).take 1) [] = true := by decide +kernel
private theorem c_81 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 81).take 1) [] = true := by decide +kernel
private theorem c_82 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 82).take 1) [] = true := by decide +kernel
private theorem c_83 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 83).take 1) [] = true := by decide +kernel
private theorem c_84 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 84).take 1) [] = true := by decide +kernel
private theorem c_85 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 85).take 1) [] = true := by decide +kernel
private theorem c_86 : checkCellSlice inv128Val 13 8 8 ((chunk13.certs.drop 86).take 1) [] = true := by decide +kernel

theorem swCellCheck_13_05_ok : ∀ c ∈ (chunk13.certs.drop 80).take 7, CellCheckValid inv128Val 13 c :=
  (list_take_mem_split 80 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_80) (list_take_mem_split 81 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_81) (list_take_mem_split 82 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_82) (list_take_mem_split 83 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_83) (list_take_mem_split 84 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_84) (list_take_mem_split 85 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_85) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_86)))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
