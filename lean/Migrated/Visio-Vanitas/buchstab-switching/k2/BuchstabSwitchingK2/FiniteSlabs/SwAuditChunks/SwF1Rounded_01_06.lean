import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_01_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 96).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 96).take 1)) (shardProof% swCellCheck_01_06_ok c_96) (by decide +kernel))
private theorem c_97 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 97).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 97).take 1)) (shardProof% swCellCheck_01_06_ok c_97) (by decide +kernel))
private theorem c_98 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 98).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 98).take 1)) (shardProof% swCellCheck_01_06_ok c_98) (by decide +kernel))
private theorem c_99 : checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 99).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 99).take 1)) (shardProof% swCellCheck_01_06_ok c_99) (by decide +kernel))
private theorem c_100 : checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 100).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 100).take 1)) (shardProof% swCellCheck_01_06_ok c_100) (by decide +kernel))
private theorem c_101 : checkCellF1RoundedSlice inv128Val 1 64 32 ((chunk01.certs.drop 101).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_01.drop 101).take 1)) (shardProof% swCellCheck_01_06_ok c_101) (by decide +kernel))

theorem swF1Rounded_01_06_ok : ∀ c ∈ (chunk01.certs.drop 96).take 6, CellSmoothedF1RoundedValid inv128Val 1 c :=
  (list_take_mem_split 96 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_96) (list_take_mem_split 97 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_97) (list_take_mem_split 98 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_98) (list_take_mem_split 99 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_99) (list_take_mem_split 100 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_100) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_101))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
