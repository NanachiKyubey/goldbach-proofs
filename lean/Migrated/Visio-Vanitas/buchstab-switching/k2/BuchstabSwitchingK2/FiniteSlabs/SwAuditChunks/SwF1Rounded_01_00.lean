import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 0).take 1) = true := by decide +kernel
private theorem c_1 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 1).take 1) = true := by decide +kernel
private theorem c_2 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 2).take 1) = true := by decide +kernel
private theorem c_3 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 3).take 1) = true := by decide +kernel
private theorem c_4 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 4).take 1) = true := by decide +kernel
private theorem c_5 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 5).take 1) = true := by decide +kernel
private theorem c_6 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 6).take 1) = true := by decide +kernel
private theorem c_7 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 7).take 1) = true := by decide +kernel
private theorem c_8 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 8).take 1) = true := by decide +kernel
private theorem c_9 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 9).take 1) = true := by decide +kernel
private theorem c_10 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 10).take 1) = true := by decide +kernel
private theorem c_11 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 11).take 1) = true := by decide +kernel
private theorem c_12 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 12).take 1) = true := by decide +kernel
private theorem c_13 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 13).take 1) = true := by decide +kernel
private theorem c_14 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 14).take 1) = true := by decide +kernel
private theorem c_15 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 15).take 1) = true := by decide +kernel

theorem swF1Rounded_01_00_ok : ∀ c ∈ (chunk01.certs.drop 0).take 16, CellSmoothedF1RoundedValid inv128Val 1 c :=
  (list_take_mem_split 0 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_0) (list_take_mem_split 1 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_1) (list_take_mem_split 2 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_2) (list_take_mem_split 3 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_3) (list_take_mem_split 4 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_4) (list_take_mem_split 5 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_5) (list_take_mem_split 6 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_6) (list_take_mem_split 7 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_7) (list_take_mem_split 8 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_8) (list_take_mem_split 9 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_9) (list_take_mem_split 10 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_10) (list_take_mem_split 11 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_11) (list_take_mem_split 12 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_12) (list_take_mem_split 13 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_13) (list_take_mem_split 14 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_14) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_15))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
