import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 48).take 1) ((missIds_10.drop 48).take 1) = true := by decide +kernel
private theorem c_49 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 49).take 1) ((missIds_10.drop 49).take 1) = true := by decide +kernel
private theorem c_50 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 50).take 1) ((missIds_10.drop 50).take 1) = true := by decide +kernel
private theorem c_51 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 51).take 1) ((missIds_10.drop 51).take 1) = true := by decide +kernel
private theorem c_52 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 52).take 1) ((missIds_10.drop 52).take 1) = true := by decide +kernel
private theorem c_53 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 53).take 1) ((missIds_10.drop 53).take 1) = true := by decide +kernel
private theorem c_54 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 54).take 1) ((missIds_10.drop 54).take 1) = true := by decide +kernel
private theorem c_55 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 55).take 1) ((missIds_10.drop 55).take 1) = true := by decide +kernel
private theorem c_56 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 56).take 1) ((missIds_10.drop 56).take 1) = true := by decide +kernel
private theorem c_57 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 57).take 1) ((missIds_10.drop 57).take 1) = true := by decide +kernel
private theorem c_58 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 58).take 1) ((missIds_10.drop 58).take 1) = true := by decide +kernel
private theorem c_59 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 59).take 1) ((missIds_10.drop 59).take 1) = true := by decide +kernel
private theorem c_60 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 60).take 1) ((missIds_10.drop 60).take 1) = true := by decide +kernel
private theorem c_61 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 61).take 1) ((missIds_10.drop 61).take 1) = true := by decide +kernel
private theorem c_62 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 62).take 1) ((missIds_10.drop 62).take 1) = true := by decide +kernel
private theorem c_63 : checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 63).take 1) ((missIds_10.drop 63).take 1) = true := by decide +kernel

theorem swCellCheck_10_03_ok : ∀ c ∈ (chunk10.certs.drop 48).take 16, CellCheckValid inv128Val 10 c :=
  (list_take_mem_split 48 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_48) (list_take_mem_split 49 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_49) (list_take_mem_split 50 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_50) (list_take_mem_split 51 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_51) (list_take_mem_split 52 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_52) (list_take_mem_split 53 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_53) (list_take_mem_split 54 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_54) (list_take_mem_split 55 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_55) (list_take_mem_split 56 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_56) (list_take_mem_split 57 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_57) (list_take_mem_split 58 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_58) (list_take_mem_split 59 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_59) (list_take_mem_split 60 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_60) (list_take_mem_split 61 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_61) (list_take_mem_split 62 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_62) (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_63))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
