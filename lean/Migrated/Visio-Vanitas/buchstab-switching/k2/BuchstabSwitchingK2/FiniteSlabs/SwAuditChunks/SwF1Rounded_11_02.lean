import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_02
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_8 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 8).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_02_ok c_8)
private theorem c_9 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 9).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_02_ok c_9)
private theorem c_10 : checkCellF1RoundedSlice inv128Val 11 16 16 ((chunk11.certs.drop 10).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_02_ok c_10)
private theorem c_11 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 11).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_02_ok c_11)

theorem swF1Rounded_11_02_ok : ∀ c ∈ (chunk11.certs.drop 8).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 8 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_8) (list_take_mem_split 9 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_9) (list_take_mem_split 10 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_10) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_11))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
