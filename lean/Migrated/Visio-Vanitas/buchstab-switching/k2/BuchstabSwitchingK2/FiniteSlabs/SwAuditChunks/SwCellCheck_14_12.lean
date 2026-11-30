import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 48).take 1) [] = true := by decide +kernel
private theorem c_49 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 49).take 1) [] = true := by decide +kernel
private theorem c_50 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 50).take 1) [] = true := by decide +kernel
private theorem c_51 : checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 51).take 1) [] = true := by decide +kernel

theorem swCellCheck_14_12_ok : ∀ c ∈ (chunk14.certs.drop 48).take 4, CellCheckValid inv128Val 14 c :=
  (list_take_mem_split 48 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_48) (list_take_mem_split 49 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_49) (list_take_mem_split 50 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_50) (checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_51))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
