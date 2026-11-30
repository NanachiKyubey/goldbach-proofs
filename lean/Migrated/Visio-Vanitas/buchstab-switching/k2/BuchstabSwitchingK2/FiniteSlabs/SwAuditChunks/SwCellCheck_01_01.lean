import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_16 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 16).take 1) ((missIds_01.drop 16).take 1) = true := by decide +kernel
private theorem c_17 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 17).take 1) ((missIds_01.drop 17).take 1) = true := by decide +kernel
private theorem c_18 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 18).take 1) ((missIds_01.drop 18).take 1) = true := by decide +kernel
private theorem c_19 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 19).take 1) ((missIds_01.drop 19).take 1) = true := by decide +kernel
private theorem c_20 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 20).take 1) ((missIds_01.drop 20).take 1) = true := by decide +kernel
private theorem c_21 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 21).take 1) ((missIds_01.drop 21).take 1) = true := by decide +kernel
private theorem c_22 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 22).take 1) ((missIds_01.drop 22).take 1) = true := by decide +kernel
private theorem c_23 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 23).take 1) ((missIds_01.drop 23).take 1) = true := by decide +kernel
private theorem c_24 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 24).take 1) ((missIds_01.drop 24).take 1) = true := by decide +kernel
private theorem c_25 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 25).take 1) ((missIds_01.drop 25).take 1) = true := by decide +kernel
private theorem c_26 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 26).take 1) ((missIds_01.drop 26).take 1) = true := by decide +kernel
private theorem c_27 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 27).take 1) ((missIds_01.drop 27).take 1) = true := by decide +kernel
private theorem c_28 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 28).take 1) ((missIds_01.drop 28).take 1) = true := by decide +kernel
private theorem c_29 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 29).take 1) ((missIds_01.drop 29).take 1) = true := by decide +kernel
private theorem c_30 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 30).take 1) ((missIds_01.drop 30).take 1) = true := by decide +kernel
private theorem c_31 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 31).take 1) ((missIds_01.drop 31).take 1) = true := by decide +kernel

theorem swCellCheck_01_01_ok : ∀ c ∈ (chunk01.certs.drop 16).take 16, CellCheckValid inv128Val 1 c :=
  (list_take_mem_split 16 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_16) (list_take_mem_split 17 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_17) (list_take_mem_split 18 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_18) (list_take_mem_split 19 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_19) (list_take_mem_split 20 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_20) (list_take_mem_split 21 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_21) (list_take_mem_split 22 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_22) (list_take_mem_split 23 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_23) (list_take_mem_split 24 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_24) (list_take_mem_split 25 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_25) (list_take_mem_split 26 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_26) (list_take_mem_split 27 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_27) (list_take_mem_split 28 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_28) (list_take_mem_split 29 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_29) (list_take_mem_split 30 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_30) (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_31))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
