import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_06
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_24 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 24).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_06_ok c_24)
private theorem c_25 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 25).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_06_ok c_25)
private theorem c_26 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 26).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_06_ok c_26)
private theorem c_27 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 27).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_06_ok c_27)

theorem swF1Rounded_11_06_ok : ∀ c ∈ (chunk11.certs.drop 24).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 24 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_24) (list_take_mem_split 25 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_25) (list_take_mem_split 26 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_26) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_27))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
