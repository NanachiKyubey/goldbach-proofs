import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_12
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 48).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_12_ok c_48)
private theorem c_49 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 49).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_12_ok c_49)
private theorem c_50 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 50).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_12_ok c_50)
private theorem c_51 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 51).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_12_ok c_51)

theorem swF1Rounded_11_12_ok : ∀ c ∈ (chunk11.certs.drop 48).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 48 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_48) (list_take_mem_split 49 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_49) (list_take_mem_split 50 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_50) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_51))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
