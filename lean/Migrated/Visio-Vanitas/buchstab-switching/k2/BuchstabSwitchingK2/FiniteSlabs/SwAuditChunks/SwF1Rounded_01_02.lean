import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_01_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 32).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 32).take 1)) (shardProof% swCellCheck_01_02_ok c_32) (by decide +kernel))
private theorem c_33 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 33).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 33).take 1)) (shardProof% swCellCheck_01_02_ok c_33) (by decide +kernel))
private theorem c_34 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 34).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 34).take 1)) (shardProof% swCellCheck_01_02_ok c_34) (by decide +kernel))
private theorem c_35 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 35).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 35).take 1)) (shardProof% swCellCheck_01_02_ok c_35) (by decide +kernel))
private theorem c_36 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 36).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 36).take 1)) (shardProof% swCellCheck_01_02_ok c_36) (by decide +kernel))
private theorem c_37 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 37).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 37).take 1)) (shardProof% swCellCheck_01_02_ok c_37) (by decide +kernel))
private theorem c_38 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 38).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 38).take 1)) (shardProof% swCellCheck_01_02_ok c_38) (by decide +kernel))
private theorem c_39 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 39).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 39).take 1)) (shardProof% swCellCheck_01_02_ok c_39) (by decide +kernel))
private theorem c_40 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 40).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 40).take 1)) (shardProof% swCellCheck_01_02_ok c_40) (by decide +kernel))
private theorem c_41 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 41).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 41).take 1)) (shardProof% swCellCheck_01_02_ok c_41) (by decide +kernel))
private theorem c_42 : checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 42).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 42).take 1)) (shardProof% swCellCheck_01_02_ok c_42) (by decide +kernel))
private theorem c_43 : checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 43).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 43).take 1)) (shardProof% swCellCheck_01_02_ok c_43) (by decide +kernel))
private theorem c_44 : checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 44).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 44).take 1)) (shardProof% swCellCheck_01_02_ok c_44) (by decide +kernel))
private theorem c_45 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 45).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 45).take 1)) (shardProof% swCellCheck_01_02_ok c_45) (by decide +kernel))
private theorem c_46 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 46).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 46).take 1)) (shardProof% swCellCheck_01_02_ok c_46) (by decide +kernel))
private theorem c_47 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 47).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 47).take 1)) (shardProof% swCellCheck_01_02_ok c_47) (by decide +kernel))

theorem swF1Rounded_01_02_ok : ∀ c ∈ (chunk01.certs.drop 32).take 16, CellSmoothedF1RoundedValid inv128Val 1 c :=
  (list_take_mem_split 32 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_32) (list_take_mem_split 33 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_33) (list_take_mem_split 34 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_34) (list_take_mem_split 35 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_35) (list_take_mem_split 36 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_36) (list_take_mem_split 37 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_37) (list_take_mem_split 38 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_38) (list_take_mem_split 39 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_39) (list_take_mem_split 40 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_40) (list_take_mem_split 41 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_41) (list_take_mem_split 42 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ c_42) (list_take_mem_split 43 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ c_43) (list_take_mem_split 44 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_46) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_47))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
