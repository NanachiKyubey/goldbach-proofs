import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_12_00
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 0).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_00_ok c_0)
private theorem c_1 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 1).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_00_ok c_1)
private theorem c_2 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 2).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_00_ok c_2)
private theorem c_3 : checkCellF1RoundedSlice inv128Val 12 8 16 ((chunk12.certs.drop 3).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_12_00_ok c_3)

theorem swF1Rounded_12_00_ok : ∀ c ∈ (chunk12.certs.drop 0).take 4, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 0 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_2) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
