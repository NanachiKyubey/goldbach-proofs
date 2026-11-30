import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_12_08
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 32).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_08_ok c_32)
private theorem c_33 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 33).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_08_ok c_33)
private theorem c_34 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 34).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_08_ok c_34)
private theorem c_35 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 35).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_08_ok c_35)

theorem swF1Rounded_12_08_ok : ∀ c ∈ (chunk12.certs.drop 32).take 4, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 32 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_32) (list_take_mem_split 33 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_33) (list_take_mem_split 34 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_34) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_35))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
