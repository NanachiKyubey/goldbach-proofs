import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_10_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 112).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_07_ok c_112)
private theorem c_113 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 113).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_07_ok c_113)
private theorem c_114 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 114).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_07_ok c_114)
private theorem c_115 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 115).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_07_ok c_115)
private theorem c_116 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 116).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_07_ok c_116)

theorem swF1Rounded_10_07_ok : ∀ c ∈ (chunk10.certs.drop 112).take 5, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 112 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_112) (list_take_mem_split 113 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_113) (list_take_mem_split 114 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_114) (list_take_mem_split 115 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_115) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_116)))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
