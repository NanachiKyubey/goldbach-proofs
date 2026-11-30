import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_07
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_28 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 28).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_07_ok c_28)
private theorem c_29 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 29).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_07_ok c_29)
private theorem c_30 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 30).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_07_ok c_30)
private theorem c_31 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 31).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_07_ok c_31)

theorem swF1Rounded_11_07_ok : ∀ c ∈ (chunk11.certs.drop 28).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 28 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_28) (list_take_mem_split 29 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_29) (list_take_mem_split 30 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_30) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_31))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
