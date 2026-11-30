import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_64 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 64).take 1) ((missIds_10.drop 64).take 1) = true := by decide +kernel
private theorem c_65 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 65).take 1) ((missIds_10.drop 65).take 1) = true := by decide +kernel
private theorem c_66 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 66).take 1) ((missIds_10.drop 66).take 1) = true := by decide +kernel
private theorem c_67 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 67).take 1) ((missIds_10.drop 67).take 1) = true := by decide +kernel
private theorem c_68 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 68).take 1) ((missIds_10.drop 68).take 1) = true := by decide +kernel
private theorem c_69 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 69).take 1) ((missIds_10.drop 69).take 1) = true := by decide +kernel
private theorem c_70 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 70).take 1) ((missIds_10.drop 70).take 1) = true := by decide +kernel
private theorem c_71 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 71).take 1) ((missIds_10.drop 71).take 1) = true := by decide +kernel
private theorem c_72 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 72).take 1) ((missIds_10.drop 72).take 1) = true := by decide +kernel
private theorem c_73 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 73).take 1) ((missIds_10.drop 73).take 1) = true := by decide +kernel
private theorem c_74 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 74).take 1) ((missIds_10.drop 74).take 1) = true := by decide +kernel
private theorem c_75 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 75).take 1) ((missIds_10.drop 75).take 1) = true := by decide +kernel
private theorem c_76 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 76).take 1) ((missIds_10.drop 76).take 1) = true := by decide +kernel
private theorem c_77 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 77).take 1) ((missIds_10.drop 77).take 1) = true := by decide +kernel
private theorem c_78 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 78).take 1) ((missIds_10.drop 78).take 1) = true := by decide +kernel
private theorem c_79 : checkCellSlice inv128Val 10 8 16 ((chunk10.certs.drop 79).take 1) ((missIds_10.drop 79).take 1) = true := by decide +kernel

theorem swCellCheck_10_04_ok : ∀ c ∈ (chunk10.certs.drop 64).take 16, CellCheckValid inv128Val 10 c :=
  (list_take_mem_split 64 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_64) (list_take_mem_split 65 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_65) (list_take_mem_split 66 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_66) (list_take_mem_split 67 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_67) (list_take_mem_split 68 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_68) (list_take_mem_split 69 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_69) (list_take_mem_split 70 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_70) (list_take_mem_split 71 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_71) (list_take_mem_split 72 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_72) (list_take_mem_split 73 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_73) (list_take_mem_split 74 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_74) (list_take_mem_split 75 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_75) (list_take_mem_split 76 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_76) (list_take_mem_split 77 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_77) (list_take_mem_split 78 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_78) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_79))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
