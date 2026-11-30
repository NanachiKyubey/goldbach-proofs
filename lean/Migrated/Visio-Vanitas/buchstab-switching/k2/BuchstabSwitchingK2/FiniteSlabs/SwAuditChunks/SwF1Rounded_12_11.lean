import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_12_11
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_44 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 44).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_11_ok c_44)
private theorem c_45 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 45).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_11_ok c_45)
private theorem c_46 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 46).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_11_ok c_46)
private theorem c_47 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 47).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_11_ok c_47)

theorem swF1Rounded_12_11_ok : ∀ c ∈ (chunk12.certs.drop 44).take 4, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 44 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_46) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_47))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
