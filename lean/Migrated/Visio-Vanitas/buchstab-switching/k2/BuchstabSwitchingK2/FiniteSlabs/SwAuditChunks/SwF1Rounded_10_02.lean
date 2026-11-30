import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 32).take 1) = true := by decide +kernel
private theorem c_33 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 33).take 1) = true := by decide +kernel
private theorem c_34 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 34).take 1) = true := by decide +kernel
private theorem c_35 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 35).take 1) = true := by decide +kernel
private theorem c_36 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 36).take 1) = true := by decide +kernel
private theorem c_37 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 37).take 1) = true := by decide +kernel
private theorem c_38 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 38).take 1) = true := by decide +kernel
private theorem c_39 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 39).take 1) = true := by decide +kernel
private theorem c_40 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 40).take 1) = true := by decide +kernel
private theorem c_41 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 41).take 1) = true := by decide +kernel
private theorem c_42 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 42).take 1) = true := by decide +kernel
private theorem c_43 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 43).take 1) = true := by decide +kernel
private theorem c_44 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 44).take 1) = true := by decide +kernel
private theorem c_45 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 45).take 1) = true := by decide +kernel
private theorem c_46 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 46).take 1) = true := by decide +kernel
private theorem c_47 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 47).take 1) = true := by decide +kernel

theorem swF1Rounded_10_02_ok : ∀ c ∈ (chunk10.certs.drop 32).take 16, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 32 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_32) (list_take_mem_split 33 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_33) (list_take_mem_split 34 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_34) (list_take_mem_split 35 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_35) (list_take_mem_split 36 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_36) (list_take_mem_split 37 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_37) (list_take_mem_split 38 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_38) (list_take_mem_split 39 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_39) (list_take_mem_split 40 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_40) (list_take_mem_split 41 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_41) (list_take_mem_split 42 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_42) (list_take_mem_split 43 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_43) (list_take_mem_split 44 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_46) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_47))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
