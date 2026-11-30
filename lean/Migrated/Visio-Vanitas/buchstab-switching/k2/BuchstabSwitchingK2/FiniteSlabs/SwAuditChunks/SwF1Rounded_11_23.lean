import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_23
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_92 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 92).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_23_ok c_92)
private theorem c_93 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 93).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_23_ok c_93)
private theorem c_94 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 94).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_23_ok c_94)
private theorem c_95 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 95).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_23_ok c_95)

theorem swF1Rounded_11_23_ok : ∀ c ∈ (chunk11.certs.drop 92).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 92 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_92) (list_take_mem_split 93 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_93) (list_take_mem_split 94 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_94) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_95))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
