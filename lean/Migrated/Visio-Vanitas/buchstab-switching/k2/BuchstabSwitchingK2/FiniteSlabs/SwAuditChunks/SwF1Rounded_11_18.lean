import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_18
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_72 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 72).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_18_ok c_72)
private theorem c_73 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 73).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_18_ok c_73)
private theorem c_74 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 74).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_18_ok c_74)
private theorem c_75 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 75).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_18_ok c_75)

theorem swF1Rounded_11_18_ok : ∀ c ∈ (chunk11.certs.drop 72).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 72 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_72) (list_take_mem_split 73 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_73) (list_take_mem_split 74 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_74) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_75))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
