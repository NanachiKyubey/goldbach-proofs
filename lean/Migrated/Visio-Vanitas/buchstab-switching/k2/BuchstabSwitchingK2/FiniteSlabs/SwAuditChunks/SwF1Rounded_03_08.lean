import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheck_03_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1TransFixedBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_128 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 128).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 128).take 1)) (shardProof% swCellCheck_03_08_ok c_128) (by decide +kernel))
private theorem c_129 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 129).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 129).take 1)) (shardProof% swCellCheck_03_08_ok c_129) (by decide +kernel))
private theorem c_130 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 130).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 130).take 1)) (shardProof% swCellCheck_03_08_ok c_130) (by decide +kernel))
private theorem c_131 : checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 131).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (checkCellF1Slice_of_fixed_trans (mpIds := ((missIds_03.drop 131).take 1)) (shardProof% swCellCheck_03_08_ok c_131) (by decide +kernel))

theorem swF1Rounded_03_08_ok : ∀ c ∈ (chunk03.certs.drop 128).take 4, CellSmoothedF1RoundedValid inv128Val 3 c :=
  (list_take_mem_split 128 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_128) (list_take_mem_split 129 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_129) (list_take_mem_split 130 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_130) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_131))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
