import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_80 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 80).take 1) = true := by decide +kernel
private theorem c_81 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 81).take 1) = true := by decide +kernel
private theorem c_82 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 82).take 1) = true := by decide +kernel
private theorem c_83 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 83).take 1) = true := by decide +kernel
private theorem c_84 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 84).take 1) = true := by decide +kernel
private theorem c_85 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 85).take 1) = true := by decide +kernel
private theorem c_86 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 86).take 1) = true := by decide +kernel
private theorem c_87 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 87).take 1) = true := by decide +kernel
private theorem c_88 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 88).take 1) = true := by decide +kernel
private theorem c_89 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 89).take 1) = true := by decide +kernel
private theorem c_90 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 90).take 1) = true := by decide +kernel
private theorem c_91 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 91).take 1) = true := by decide +kernel
private theorem c_92 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 92).take 1) = true := by decide +kernel
private theorem c_93 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 93).take 1) = true := by decide +kernel
private theorem c_94 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 94).take 1) = true := by decide +kernel
private theorem c_95 : checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 95).take 1) = true := by decide +kernel

theorem swF1Rounded_10_05_ok : ∀ c ∈ (chunk10.certs.drop 80).take 16, CellSmoothedF1RoundedValid inv128Val 10 c :=
  (list_take_mem_split 80 1 15 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_80) (list_take_mem_split 81 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_81) (list_take_mem_split 82 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_82) (list_take_mem_split 83 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_83) (list_take_mem_split 84 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_84) (list_take_mem_split 85 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_85) (list_take_mem_split 86 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_86) (list_take_mem_split 87 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_87) (list_take_mem_split 88 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_88) (list_take_mem_split 89 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_89) (list_take_mem_split 90 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_90) (list_take_mem_split 91 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_91) (list_take_mem_split 92 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_92) (list_take_mem_split 93 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_93) (list_take_mem_split 94 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_94) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_95))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
