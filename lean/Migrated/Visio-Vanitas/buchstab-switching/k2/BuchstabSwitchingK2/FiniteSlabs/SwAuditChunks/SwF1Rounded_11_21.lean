import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_21
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_84 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 84).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_21_ok c_84)
private theorem c_85 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 85).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_21_ok c_85)
private theorem c_86 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 86).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_21_ok c_86)
private theorem c_87 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 87).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_21_ok c_87)

theorem swF1Rounded_11_21_ok : ∀ c ∈ (chunk11.certs.drop 84).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 84 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_84) (list_take_mem_split 85 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_85) (list_take_mem_split 86 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_86) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_87))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
