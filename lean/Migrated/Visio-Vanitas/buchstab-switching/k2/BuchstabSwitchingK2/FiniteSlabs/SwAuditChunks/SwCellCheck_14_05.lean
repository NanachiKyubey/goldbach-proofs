import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_20 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 20).take 1) [] = true := by decide +kernel
private theorem c_21 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 21).take 1) [] = true := by decide +kernel
private theorem c_22 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 22).take 1) [] = true := by decide +kernel
private theorem c_23 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 23).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_05_ok : ∀ c ∈ (chunk14.certs.drop 20).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 20 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_20) (list_take_mem_split 21 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_21) (list_take_mem_split 22 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_22) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_23))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
