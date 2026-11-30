import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 96).take 1) = true := by decide +kernel
private theorem c_97 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 97).take 1) = true := by decide +kernel
private theorem c_98 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 98).take 1) = true := by decide +kernel
private theorem c_99 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 99).take 1) = true := by decide +kernel
private theorem c_100 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 100).take 1) = true := by decide +kernel
private theorem c_101 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 101).take 1) = true := by decide +kernel
private theorem c_102 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 102).take 1) = true := by decide +kernel
private theorem c_103 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 103).take 1) = true := by decide +kernel
private theorem c_104 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 104).take 1) = true := by decide +kernel
private theorem c_105 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 105).take 1) = true := by decide +kernel
private theorem c_106 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 106).take 1) = true := by decide +kernel
private theorem c_107 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 107).take 1) = true := by decide +kernel
private theorem c_108 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 108).take 1) = true := by decide +kernel
private theorem c_109 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 109).take 1) = true := by decide +kernel
private theorem c_110 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 110).take 1) = true := by decide +kernel
private theorem c_111 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 111).take 1) = true := by decide +kernel

theorem swF1Rounded_10_06_ok : ∀ c ∈ (chunk10.certs.drop 96).take 16, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 96 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_96) (list_take_mem_split 97 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_97) (list_take_mem_split 98 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_98) (list_take_mem_split 99 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_99) (list_take_mem_split 100 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_100) (list_take_mem_split 101 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_101) (list_take_mem_split 102 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_102) (list_take_mem_split 103 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_103) (list_take_mem_split 104 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_104) (list_take_mem_split 105 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_105) (list_take_mem_split 106 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_106) (list_take_mem_split 107 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_107) (list_take_mem_split 108 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_108) (list_take_mem_split 109 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_109) (list_take_mem_split 110 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_110) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_111))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
