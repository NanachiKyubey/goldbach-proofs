import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 32).take 1) ((missIds_01.drop 32).take 1) = true := by decide +kernel
private theorem c_33 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 33).take 1) ((missIds_01.drop 33).take 1) = true := by decide +kernel
private theorem c_34 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 34).take 1) ((missIds_01.drop 34).take 1) = true := by decide +kernel
private theorem c_35 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 35).take 1) ((missIds_01.drop 35).take 1) = true := by decide +kernel
private theorem c_36 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 36).take 1) ((missIds_01.drop 36).take 1) = true := by decide +kernel
private theorem c_37 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 37).take 1) ((missIds_01.drop 37).take 1) = true := by decide +kernel
private theorem c_38 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 38).take 1) ((missIds_01.drop 38).take 1) = true := by decide +kernel
private theorem c_39 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 39).take 1) ((missIds_01.drop 39).take 1) = true := by decide +kernel
private theorem c_40 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 40).take 1) ((missIds_01.drop 40).take 1) = true := by decide +kernel
private theorem c_41 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 41).take 1) ((missIds_01.drop 41).take 1) = true := by decide +kernel
private theorem c_42 : checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 42).take 1) ((missIds_01.drop 42).take 1) = true := by decide +kernel
private theorem c_43 : checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 43).take 1) ((missIds_01.drop 43).take 1) = true := by decide +kernel
private theorem c_44 : checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 44).take 1) ((missIds_01.drop 44).take 1) = true := by decide +kernel
private theorem c_45 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 45).take 1) ((missIds_01.drop 45).take 1) = true := by decide +kernel
private theorem c_46 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 46).take 1) ((missIds_01.drop 46).take 1) = true := by decide +kernel
private theorem c_47 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 47).take 1) ((missIds_01.drop 47).take 1) = true := by decide +kernel

theorem swCellCheck_01_02_ok : ∀ c ∈ (chunk01.certs.drop 32).take 16, CellCheckValid inv128Val 1 c :=
  (list_take_mem_split 32 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_32) (list_take_mem_split 33 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_33) (list_take_mem_split 34 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_34) (list_take_mem_split 35 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_35) (list_take_mem_split 36 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_36) (list_take_mem_split 37 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_37) (list_take_mem_split 38 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_38) (list_take_mem_split 39 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_39) (list_take_mem_split 40 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_40) (list_take_mem_split 41 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_41) (list_take_mem_split 42 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_42) (list_take_mem_split 43 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ c_43) (list_take_mem_split 44 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_46) (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_47))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
