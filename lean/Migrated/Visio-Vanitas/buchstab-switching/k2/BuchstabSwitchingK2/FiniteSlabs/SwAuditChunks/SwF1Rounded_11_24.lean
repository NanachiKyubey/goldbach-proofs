import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_24
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 96).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_24_ok c_96)
private theorem c_97 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 97).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_24_ok c_97)
private theorem c_98 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 98).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_24_ok c_98)
private theorem c_99 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 99).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_24_ok c_99)

theorem swF1Rounded_11_24_ok : ∀ c ∈ (chunk11.certs.drop 96).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 96 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_96) (list_take_mem_split 97 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_97) (list_take_mem_split 98 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_98) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_99))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
