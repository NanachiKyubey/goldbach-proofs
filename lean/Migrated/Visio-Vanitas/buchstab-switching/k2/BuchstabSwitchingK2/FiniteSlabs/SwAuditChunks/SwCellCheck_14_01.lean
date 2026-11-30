import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 4).take 1) [] = true := by decide +kernel
private theorem c_5 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 5).take 1) [] = true := by decide +kernel
private theorem c_6 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 6).take 1) [] = true := by decide +kernel
private theorem c_7 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 7).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_01_ok : ∀ c ∈ (chunk14.certs.drop 4).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 4 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_6) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
