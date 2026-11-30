import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 112).take 1) ((missIds_09.drop 112).take 1) = true := by decide +kernel
private theorem c_113 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 113).take 1) ((missIds_09.drop 113).take 1) = true := by decide +kernel
private theorem c_114 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 114).take 1) ((missIds_09.drop 114).take 1) = true := by decide +kernel
private theorem c_115 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 115).take 1) ((missIds_09.drop 115).take 1) = true := by decide +kernel
private theorem c_116 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 116).take 1) ((missIds_09.drop 116).take 1) = true := by decide +kernel
private theorem c_117 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 117).take 1) ((missIds_09.drop 117).take 1) = true := by decide +kernel
private theorem c_118 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 118).take 1) ((missIds_09.drop 118).take 1) = true := by decide +kernel
private theorem c_119 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 119).take 1) ((missIds_09.drop 119).take 1) = true := by decide +kernel
private theorem c_120 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 120).take 1) ((missIds_09.drop 120).take 1) = true := by decide +kernel
private theorem c_121 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 121).take 1) ((missIds_09.drop 121).take 1) = true := by decide +kernel
private theorem c_122 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 122).take 1) ((missIds_09.drop 122).take 1) = true := by decide +kernel
private theorem c_123 : checkCellSlice inv128Val 9 16 16 ((chunk09.certs.drop 123).take 1) ((missIds_09.drop 123).take 1) = true := by decide +kernel

theorem swCellCheck_09_07_ok : ∀ c ∈ (chunk09.certs.drop 112).take 12, CellCheckValid inv128Val 9 c :=
  (list_take_mem_split 112 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_112) (list_take_mem_split 113 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_113) (list_take_mem_split 114 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_114) (list_take_mem_split 115 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_115) (list_take_mem_split 116 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_116) (list_take_mem_split 117 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_117) (list_take_mem_split 118 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_118) (list_take_mem_split 119 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_119) (list_take_mem_split 120 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_120) (list_take_mem_split 121 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_121) (list_take_mem_split 122 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_122) (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_123))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
