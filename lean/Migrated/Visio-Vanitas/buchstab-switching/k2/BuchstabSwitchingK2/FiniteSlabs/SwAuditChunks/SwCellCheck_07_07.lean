import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 112).take 1) ((missIds_07.drop 112).take 1) = true := by decide +kernel
private theorem c_113 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 113).take 1) ((missIds_07.drop 113).take 1) = true := by decide +kernel
private theorem c_114 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 114).take 1) ((missIds_07.drop 114).take 1) = true := by decide +kernel
private theorem c_115 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 115).take 1) ((missIds_07.drop 115).take 1) = true := by decide +kernel
private theorem c_116 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 116).take 1) ((missIds_07.drop 116).take 1) = true := by decide +kernel
private theorem c_117 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 117).take 1) ((missIds_07.drop 117).take 1) = true := by decide +kernel
private theorem c_118 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 118).take 1) ((missIds_07.drop 118).take 1) = true := by decide +kernel
private theorem c_119 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 119).take 1) ((missIds_07.drop 119).take 1) = true := by decide +kernel
private theorem c_120 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 120).take 1) ((missIds_07.drop 120).take 1) = true := by decide +kernel
private theorem c_121 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 121).take 1) ((missIds_07.drop 121).take 1) = true := by decide +kernel
private theorem c_122 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 122).take 1) ((missIds_07.drop 122).take 1) = true := by decide +kernel
private theorem c_123 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 123).take 1) ((missIds_07.drop 123).take 1) = true := by decide +kernel
private theorem c_124 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 124).take 1) ((missIds_07.drop 124).take 1) = true := by decide +kernel
private theorem c_125 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 125).take 1) ((missIds_07.drop 125).take 1) = true := by decide +kernel
private theorem c_126 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 126).take 1) ((missIds_07.drop 126).take 1) = true := by decide +kernel
private theorem c_127 : checkCellSlice inv128Val 7 16 16 ((chunk07.certs.drop 127).take 1) ((missIds_07.drop 127).take 1) = true := by decide +kernel

theorem swCellCheck_07_07_ok : ∀ c ∈ (chunk07.certs.drop 112).take 16, CellCheckValid inv128Val 7 c :=
  (list_take_mem_split 112 1 15 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_112) (list_take_mem_split 113 1 14 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_113) (list_take_mem_split 114 1 13 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_114) (list_take_mem_split 115 1 12 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_115) (list_take_mem_split 116 1 11 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_116) (list_take_mem_split 117 1 10 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_117) (list_take_mem_split 118 1 9 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_118) (list_take_mem_split 119 1 8 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_119) (list_take_mem_split 120 1 7 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_120) (list_take_mem_split 121 1 6 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_121) (list_take_mem_split 122 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_122) (list_take_mem_split 123 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_123) (list_take_mem_split 124 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_124) (list_take_mem_split 125 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_125) (list_take_mem_split 126 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_126) (checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_127))))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
