import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_11_19
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_76 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 76).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_19_ok c_76)
private theorem c_77 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 77).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_19_ok c_77)
private theorem c_78 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 78).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_19_ok c_78)
private theorem c_79 : checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 79).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_11_19_ok c_79)

theorem swF1Rounded_11_19_ok : ∀ c ∈ (chunk11.certs.drop 76).take 4, CellSmoothedF1RoundedValid inv128Val 11 c :=
  (list_take_mem_split 76 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_76) (list_take_mem_split 77 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_77) (list_take_mem_split 78 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_78) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_79))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
