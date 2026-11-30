import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 96).take 1) ((missIds_10.drop 96).take 1) = true := by decide +kernel
private theorem c_97 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 97).take 1) ((missIds_10.drop 97).take 1) = true := by decide +kernel
private theorem c_98 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 98).take 1) ((missIds_10.drop 98).take 1) = true := by decide +kernel
private theorem c_99 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 99).take 1) ((missIds_10.drop 99).take 1) = true := by decide +kernel
private theorem c_100 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 100).take 1) ((missIds_10.drop 100).take 1) = true := by decide +kernel
private theorem c_101 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 101).take 1) ((missIds_10.drop 101).take 1) = true := by decide +kernel
private theorem c_102 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 102).take 1) ((missIds_10.drop 102).take 1) = true := by decide +kernel
private theorem c_103 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 103).take 1) ((missIds_10.drop 103).take 1) = true := by decide +kernel
private theorem c_104 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 104).take 1) ((missIds_10.drop 104).take 1) = true := by decide +kernel
private theorem c_105 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 105).take 1) ((missIds_10.drop 105).take 1) = true := by decide +kernel
private theorem c_106 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 106).take 1) ((missIds_10.drop 106).take 1) = true := by decide +kernel
private theorem c_107 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 107).take 1) ((missIds_10.drop 107).take 1) = true := by decide +kernel
private theorem c_108 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 108).take 1) ((missIds_10.drop 108).take 1) = true := by decide +kernel
private theorem c_109 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 109).take 1) ((missIds_10.drop 109).take 1) = true := by decide +kernel
private theorem c_110 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 110).take 1) ((missIds_10.drop 110).take 1) = true := by decide +kernel
private theorem c_111 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 111).take 1) ((missIds_10.drop 111).take 1) = true := by decide +kernel

theorem swCellCheck_10_06_ok : ∀ c ∈ (chunk10.certs.drop 96).take 16, CellCheckValid inv128Val 10 c :=
  (list_take_mem_split 96 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_96) (list_take_mem_split 97 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_97) (list_take_mem_split 98 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_98) (list_take_mem_split 99 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_99) (list_take_mem_split 100 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_100) (list_take_mem_split 101 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_101) (list_take_mem_split 102 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_102) (list_take_mem_split 103 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_103) (list_take_mem_split 104 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_104) (list_take_mem_split 105 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_105) (list_take_mem_split 106 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_106) (list_take_mem_split 107 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_107) (list_take_mem_split 108 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_108) (list_take_mem_split 109 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_109) (list_take_mem_split 110 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_110) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_111))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
