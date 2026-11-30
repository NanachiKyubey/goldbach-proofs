import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_12_13
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_52 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 52).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_13_ok c_52)
private theorem c_53 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 53).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_13_ok c_53)
private theorem c_54 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 54).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_13_ok c_54)
private theorem c_55 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 55).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_13_ok c_55)

theorem swF1Rounded_12_13_ok : ∀ c ∈ (chunk12.certs.drop 52).take 4, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 52 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_52) (list_take_mem_split 53 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_53) (list_take_mem_split 54 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_54) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_55))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
