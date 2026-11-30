import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 96).take 1) ((missIds_11.drop 96).take 1) = true := by decide +kernel
private theorem c_97 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 97).take 1) ((missIds_11.drop 97).take 1) = true := by decide +kernel
private theorem c_98 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 98).take 1) ((missIds_11.drop 98).take 1) = true := by decide +kernel
private theorem c_99 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 99).take 1) ((missIds_11.drop 99).take 1) = true := by decide +kernel
private theorem c_100 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 100).take 1) ((missIds_11.drop 100).take 1) = true := by decide +kernel
private theorem c_101 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 101).take 1) ((missIds_11.drop 101).take 1) = true := by decide +kernel
private theorem c_102 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 102).take 1) ((missIds_11.drop 102).take 1) = true := by decide +kernel
private theorem c_103 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 103).take 1) ((missIds_11.drop 103).take 1) = true := by decide +kernel
private theorem c_104 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 104).take 1) ((missIds_11.drop 104).take 1) = true := by decide +kernel
private theorem c_105 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 105).take 1) ((missIds_11.drop 105).take 1) = true := by decide +kernel
private theorem c_106 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 106).take 1) ((missIds_11.drop 106).take 1) = true := by decide +kernel
private theorem c_107 : checkCellSlice inv128Val 11 16 8 ((chunk11.certs.drop 107).take 1) ((missIds_11.drop 107).take 1) = true := by decide +kernel

theorem swCellCheck_11_06_ok : ∀ c ∈ (chunk11.certs.drop 96).take 12, CellCheckValid inv128Val 11 c :=
  (list_take_mem_split 96 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_96) (list_take_mem_split 97 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_97) (list_take_mem_split 98 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_98) (list_take_mem_split 99 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_99) (list_take_mem_split 100 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_100) (list_take_mem_split 101 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_101) (list_take_mem_split 102 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_102) (list_take_mem_split 103 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_103) (list_take_mem_split 104 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_104) (list_take_mem_split 105 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_105) (list_take_mem_split 106 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_106) (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 7) ⟨8, rfl⟩ ⟨16, rfl⟩ c_107))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
