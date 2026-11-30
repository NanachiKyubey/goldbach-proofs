import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_144 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 144).take 1) = true := by decide +kernel
private theorem c_145 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 145).take 1) = true := by decide +kernel
private theorem c_146 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 146).take 1) = true := by decide +kernel
private theorem c_147 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 147).take 1) = true := by decide +kernel
private theorem c_148 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 148).take 1) = true := by decide +kernel
private theorem c_149 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 149).take 1) = true := by decide +kernel
private theorem c_150 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 150).take 1) = true := by decide +kernel
private theorem c_151 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 151).take 1) = true := by decide +kernel
private theorem c_152 : checkCellF1RoundedSlice inv128Val 4 32 16 ((chunk04.certs.drop 152).take 1) = true := by decide +kernel

theorem swF1Rounded_04_09_ok : ∀ c ∈ (chunk04.certs.drop 144).take 9, CellSmoothedF1RoundedValid inv128Val 4 c :=
  (list_take_mem_split 144 1 8 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_144) (list_take_mem_split 145 1 7 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_145) (list_take_mem_split 146 1 6 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_146) (list_take_mem_split 147 1 5 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_147) (list_take_mem_split 148 1 4 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_148) (list_take_mem_split 149 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_149) (list_take_mem_split 150 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_150) (list_take_mem_split 151 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_151) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ c_152)))))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
