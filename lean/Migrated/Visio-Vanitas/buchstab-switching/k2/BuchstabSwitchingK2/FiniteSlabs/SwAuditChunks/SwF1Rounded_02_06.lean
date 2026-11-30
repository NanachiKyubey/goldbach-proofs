import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_02_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 96).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 96).take 1)) (shardProof% swCellCheck_02_06_ok c_96) (by decide +kernel))
private theorem c_97 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 97).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 97).take 1)) (shardProof% swCellCheck_02_06_ok c_97) (by decide +kernel))
private theorem c_98 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 98).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 98).take 1)) (shardProof% swCellCheck_02_06_ok c_98) (by decide +kernel))
private theorem c_99 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 99).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 99).take 1)) (shardProof% swCellCheck_02_06_ok c_99) (by decide +kernel))
private theorem c_100 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 100).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 100).take 1)) (shardProof% swCellCheck_02_06_ok c_100) (by decide +kernel))
private theorem c_101 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 101).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 101).take 1)) (shardProof% swCellCheck_02_06_ok c_101) (by decide +kernel))
private theorem c_102 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 102).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 102).take 1)) (shardProof% swCellCheck_02_06_ok c_102) (by decide +kernel))
private theorem c_103 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 103).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 103).take 1)) (shardProof% swCellCheck_02_06_ok c_103) (by decide +kernel))
private theorem c_104 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 104).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 104).take 1)) (shardProof% swCellCheck_02_06_ok c_104) (by decide +kernel))
private theorem c_105 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 105).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 105).take 1)) (shardProof% swCellCheck_02_06_ok c_105) (by decide +kernel))
private theorem c_106 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 106).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 106).take 1)) (shardProof% swCellCheck_02_06_ok c_106) (by decide +kernel))
private theorem c_107 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 107).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 107).take 1)) (shardProof% swCellCheck_02_06_ok c_107) (by decide +kernel))
private theorem c_108 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 108).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 108).take 1)) (shardProof% swCellCheck_02_06_ok c_108) (by decide +kernel))
private theorem c_109 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 109).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 109).take 1)) (shardProof% swCellCheck_02_06_ok c_109) (by decide +kernel))
private theorem c_110 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 110).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 110).take 1)) (shardProof% swCellCheck_02_06_ok c_110) (by decide +kernel))
private theorem c_111 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 111).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 111).take 1)) (shardProof% swCellCheck_02_06_ok c_111) (by decide +kernel))

theorem swF1Rounded_02_06_ok : ∀ c ∈ (chunk02.certs.drop 96).take 16, CellSmoothedF1RoundedValid inv128Val 2 c :=
  (list_take_mem_split 96 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_96) (list_take_mem_split 97 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_97) (list_take_mem_split 98 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_98) (list_take_mem_split 99 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_99) (list_take_mem_split 100 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_100) (list_take_mem_split 101 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_101) (list_take_mem_split 102 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_102) (list_take_mem_split 103 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_103) (list_take_mem_split 104 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_104) (list_take_mem_split 105 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_105) (list_take_mem_split 106 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_106) (list_take_mem_split 107 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_107) (list_take_mem_split 108 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_108) (list_take_mem_split 109 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_109) (list_take_mem_split 110 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_110) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_111))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
