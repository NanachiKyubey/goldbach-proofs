import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_16 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 16).take 1) = true := by decide +kernel
private theorem c_17 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 17).take 1) = true := by decide +kernel
private theorem c_18 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 18).take 1) = true := by decide +kernel
private theorem c_19 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 19).take 1) = true := by decide +kernel
private theorem c_20 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 20).take 1) = true := by decide +kernel
private theorem c_21 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 21).take 1) = true := by decide +kernel
private theorem c_22 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 22).take 1) = true := by decide +kernel
private theorem c_23 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 23).take 1) = true := by decide +kernel
private theorem c_24 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 24).take 1) = true := by decide +kernel
private theorem c_25 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 25).take 1) = true := by decide +kernel
private theorem c_26 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 26).take 1) = true := by decide +kernel
private theorem c_27 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 27).take 1) = true := by decide +kernel
private theorem c_28 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 28).take 1) = true := by decide +kernel
private theorem c_29 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 29).take 1) = true := by decide +kernel
private theorem c_30 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 30).take 1) = true := by decide +kernel
private theorem c_31 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 31).take 1) = true := by decide +kernel

theorem swF1Rounded_01_01_ok : ∀ c ∈ (chunk01.certs.drop 16).take 16, CellSmoothedF1RoundedValid inv128Val 1 c :=
  (list_take_mem_split 16 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_16) (list_take_mem_split 17 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_17) (list_take_mem_split 18 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_18) (list_take_mem_split 19 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_19) (list_take_mem_split 20 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_20) (list_take_mem_split 21 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_21) (list_take_mem_split 22 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_22) (list_take_mem_split 23 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_23) (list_take_mem_split 24 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_24) (list_take_mem_split 25 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_25) (list_take_mem_split 26 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_26) (list_take_mem_split 27 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_27) (list_take_mem_split 28 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_28) (list_take_mem_split 29 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_29) (list_take_mem_split 30 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_30) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_31))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
