import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_14
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_56 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 56).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_14_ok c_56)
private theorem c_57 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 57).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_14_ok c_57)
private theorem c_58 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 58).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_14_ok c_58)
private theorem c_59 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 59).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_14_ok c_59)

theorem swF1Rounded_11_14_ok : ∀ c ∈ (chunk11.certs.drop 56).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 56 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_56) (list_take_mem_split 57 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_57) (list_take_mem_split 58 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_58) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_59))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
