import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_128 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 128).take 1) = true := by decide +kernel
private theorem c_129 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 129).take 1) = true := by decide +kernel
private theorem c_130 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 130).take 1) = true := by decide +kernel
private theorem c_131 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 131).take 1) = true := by decide +kernel
private theorem c_132 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 132).take 1) = true := by decide +kernel
private theorem c_133 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 133).take 1) = true := by decide +kernel
private theorem c_134 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 134).take 1) = true := by decide +kernel
private theorem c_135 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 135).take 1) = true := by decide +kernel
private theorem c_136 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 136).take 1) = true := by decide +kernel
private theorem c_137 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 137).take 1) = true := by decide +kernel
private theorem c_138 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 138).take 1) = true := by decide +kernel
private theorem c_139 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 139).take 1) = true := by decide +kernel
private theorem c_140 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 140).take 1) = true := by decide +kernel
private theorem c_141 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 141).take 1) = true := by decide +kernel
private theorem c_142 : checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 142).take 1) = true := by decide +kernel

theorem swF1Rounded_05_08_ok : ∀ c ∈ (chunk05.certs.drop 128).take 15, CellSmoothedF1RoundedValid inv128Val 5 c :=
  (list_take_mem_split 128 1 14 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_128) (list_take_mem_split 129 1 13 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_129) (list_take_mem_split 130 1 12 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_130) (list_take_mem_split 131 1 11 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_131) (list_take_mem_split 132 1 10 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_132) (list_take_mem_split 133 1 9 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_133) (list_take_mem_split 134 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_134) (list_take_mem_split 135 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_135) (list_take_mem_split 136 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_136) (list_take_mem_split 137 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_137) (list_take_mem_split 138 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_138) (list_take_mem_split 139 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_139) (list_take_mem_split 140 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_140) (list_take_mem_split 141 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_141) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ c_142)))))))))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
