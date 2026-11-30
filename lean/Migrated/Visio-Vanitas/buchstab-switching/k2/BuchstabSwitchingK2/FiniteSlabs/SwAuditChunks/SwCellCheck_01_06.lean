import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_96 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 96).take 1) ((missIds_01.drop 96).take 1) = true := by decide +kernel
private theorem c_97 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 97).take 1) ((missIds_01.drop 97).take 1) = true := by decide +kernel
private theorem c_98 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 98).take 1) ((missIds_01.drop 98).take 1) = true := by decide +kernel
private theorem c_99 : checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 99).take 1) ((missIds_01.drop 99).take 1) = true := by decide +kernel
private theorem c_100 : checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 100).take 1) ((missIds_01.drop 100).take 1) = true := by decide +kernel
private theorem c_101 : checkCellSlice inv128Val 1 64 32 ((chunk01.certs.drop 101).take 1) ((missIds_01.drop 101).take 1) = true := by decide +kernel

theorem swCellCheck_01_06_ok : ∀ c ∈ (chunk01.certs.drop 96).take 6, CellCheckValid inv128Val 1 c :=
  (list_take_mem_split 96 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_96) (list_take_mem_split 97 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_97) (list_take_mem_split 98 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_98) (list_take_mem_split 99 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ c_99) (list_take_mem_split 100 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_100) (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_101))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
