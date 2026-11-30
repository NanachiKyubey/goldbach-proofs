import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_01
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 4).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_01_ok c_4)
private theorem c_5 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 5).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_01_ok c_5)
private theorem c_6 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 6).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_01_ok c_6)
private theorem c_7 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 7).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_01_ok c_7)

theorem swF1Rounded_11_01_ok : ∀ c ∈ (chunk11.certs.drop 4).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 4 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_6) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
