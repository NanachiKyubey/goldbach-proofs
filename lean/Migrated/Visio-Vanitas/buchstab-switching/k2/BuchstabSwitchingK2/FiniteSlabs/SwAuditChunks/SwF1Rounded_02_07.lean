import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_02_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 112).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 112).take 1)) (shardProof% swCellCheck_02_07_ok c_112) (by decide +kernel))
private theorem c_113 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 113).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 113).take 1)) (shardProof% swCellCheck_02_07_ok c_113) (by decide +kernel))
private theorem c_114 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 114).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 114).take 1)) (shardProof% swCellCheck_02_07_ok c_114) (by decide +kernel))
private theorem c_115 : checkCellF1RoundedSlice inv128Val 2 32 32 ((chunk02.certs.drop 115).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 115).take 1)) (shardProof% swCellCheck_02_07_ok c_115) (by decide +kernel))
private theorem c_116 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 116).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 116).take 1)) (shardProof% swCellCheck_02_07_ok c_116) (by decide +kernel))
private theorem c_117 : checkCellF1RoundedSlice inv128Val 2 64 32 ((chunk02.certs.drop 117).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_02.drop 117).take 1)) (shardProof% swCellCheck_02_07_ok c_117) (by decide +kernel))

theorem swF1Rounded_02_07_ok : ∀ c ∈ (chunk02.certs.drop 112).take 6, CellSmoothedF1RoundedValid inv128Val 2 c :=
  (list_take_mem_split 112 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_112) (list_take_mem_split 113 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_113) (list_take_mem_split 114 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_114) (list_take_mem_split 115 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_115) (list_take_mem_split 116 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_116) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_117))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
