import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 48).take 1) = true := by decide +kernel
private theorem c_49 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 49).take 1) = true := by decide +kernel
private theorem c_50 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 50).take 1) = true := by decide +kernel
private theorem c_51 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 51).take 1) = true := by decide +kernel
private theorem c_52 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 52).take 1) = true := by decide +kernel
private theorem c_53 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 53).take 1) = true := by decide +kernel
private theorem c_54 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 54).take 1) = true := by decide +kernel
private theorem c_55 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 55).take 1) = true := by decide +kernel
private theorem c_56 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 56).take 1) = true := by decide +kernel
private theorem c_57 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 57).take 1) = true := by decide +kernel
private theorem c_58 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 58).take 1) = true := by decide +kernel
private theorem c_59 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 59).take 1) = true := by decide +kernel
private theorem c_60 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 60).take 1) = true := by decide +kernel
private theorem c_61 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 61).take 1) = true := by decide +kernel
private theorem c_62 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 62).take 1) = true := by decide +kernel
private theorem c_63 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 63).take 1) = true := by decide +kernel

theorem swF1Rounded_10_03_ok : ∀ c ∈ (chunk10.certs.drop 48).take 16, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 48 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_48) (list_take_mem_split 49 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_49) (list_take_mem_split 50 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_50) (list_take_mem_split 51 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_51) (list_take_mem_split 52 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_52) (list_take_mem_split 53 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_53) (list_take_mem_split 54 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_54) (list_take_mem_split 55 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_55) (list_take_mem_split 56 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_56) (list_take_mem_split 57 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_57) (list_take_mem_split 58 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_58) (list_take_mem_split 59 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_59) (list_take_mem_split 60 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_60) (list_take_mem_split 61 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_61) (list_take_mem_split 62 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_62) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_63))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
