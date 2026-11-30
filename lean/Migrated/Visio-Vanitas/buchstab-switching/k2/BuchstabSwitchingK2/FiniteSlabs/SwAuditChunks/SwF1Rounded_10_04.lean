import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCachedShardProof
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_10_04
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedLowBridge
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_64 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 64).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_64)
private theorem c_65 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 65).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_65)
private theorem c_66 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 66).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_66)
private theorem c_67 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 67).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_67)
private theorem c_68 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 68).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_68)
private theorem c_69 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 69).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_69)
private theorem c_70 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 70).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_70)
private theorem c_71 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 71).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_71)
private theorem c_72 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 72).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_72)
private theorem c_73 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 73).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_73)
private theorem c_74 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 74).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_74)
private theorem c_75 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 75).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_75)
private theorem c_76 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 76).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_76)
private theorem c_77 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 77).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_77)
private theorem c_78 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 78).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_78)
private theorem c_79 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 79).take 1) = true :=
  checkCellF1RoundedSlice_of_low (by decide +kernel) (shardProof% swF1Check_10_04_ok c_79)

theorem swF1Rounded_10_04_ok : ∀ c ∈ (chunk10.certs.drop 64).take 16, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 64 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_64) (list_take_mem_split 65 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_65) (list_take_mem_split 66 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_66) (list_take_mem_split 67 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_67) (list_take_mem_split 68 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_68) (list_take_mem_split 69 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_69) (list_take_mem_split 70 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_70) (list_take_mem_split 71 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_71) (list_take_mem_split 72 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_72) (list_take_mem_split 73 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_73) (list_take_mem_split 74 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_74) (list_take_mem_split 75 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_75) (list_take_mem_split 76 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_76) (list_take_mem_split 77 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_77) (list_take_mem_split 78 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_78) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_79))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
