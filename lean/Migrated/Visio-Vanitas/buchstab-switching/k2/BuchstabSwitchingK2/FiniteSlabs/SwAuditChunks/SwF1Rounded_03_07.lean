import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_03_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 112).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 112).take 1)) (shardProof% swCellCheck_03_07_ok c_112) (by decide +kernel))
private theorem c_113 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 113).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 113).take 1)) (shardProof% swCellCheck_03_07_ok c_113) (by decide +kernel))
private theorem c_114 : checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 114).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 114).take 1)) (shardProof% swCellCheck_03_07_ok c_114) (by decide +kernel))
private theorem c_115 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 115).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 115).take 1)) (shardProof% swCellCheck_03_07_ok c_115) (by decide +kernel))
private theorem c_116 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 116).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 116).take 1)) (shardProof% swCellCheck_03_07_ok c_116) (by decide +kernel))
private theorem c_117 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 117).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 117).take 1)) (shardProof% swCellCheck_03_07_ok c_117) (by decide +kernel))
private theorem c_118 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 118).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 118).take 1)) (shardProof% swCellCheck_03_07_ok c_118) (by decide +kernel))
private theorem c_119 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 119).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 119).take 1)) (shardProof% swCellCheck_03_07_ok c_119) (by decide +kernel))
private theorem c_120 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 120).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 120).take 1)) (shardProof% swCellCheck_03_07_ok c_120) (by decide +kernel))
private theorem c_121 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 121).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 121).take 1)) (shardProof% swCellCheck_03_07_ok c_121) (by decide +kernel))
private theorem c_122 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 122).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 122).take 1)) (shardProof% swCellCheck_03_07_ok c_122) (by decide +kernel))
private theorem c_123 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 123).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 123).take 1)) (shardProof% swCellCheck_03_07_ok c_123) (by decide +kernel))
private theorem c_124 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 124).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 124).take 1)) (shardProof% swCellCheck_03_07_ok c_124) (by decide +kernel))
private theorem c_125 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 125).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 125).take 1)) (shardProof% swCellCheck_03_07_ok c_125) (by decide +kernel))
private theorem c_126 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 126).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 126).take 1)) (shardProof% swCellCheck_03_07_ok c_126) (by decide +kernel))
private theorem c_127 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 127).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 127).take 1)) (shardProof% swCellCheck_03_07_ok c_127) (by decide +kernel))

theorem swF1Rounded_03_07_ok : ∀ c ∈ (chunk03.certs.drop 112).take 16, CellSmoothedF1RoundedValid inv128Val 3 c :=
  (list_take_mem_split 112 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_112) (list_take_mem_split 113 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_113) (list_take_mem_split 114 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_114) (list_take_mem_split 115 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_115) (list_take_mem_split 116 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_116) (list_take_mem_split 117 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_117) (list_take_mem_split 118 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_118) (list_take_mem_split 119 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_119) (list_take_mem_split 120 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_120) (list_take_mem_split 121 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_121) (list_take_mem_split 122 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_122) (list_take_mem_split 123 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_123) (list_take_mem_split 124 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_124) (list_take_mem_split 125 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_125) (list_take_mem_split 126 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_126) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_127))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
