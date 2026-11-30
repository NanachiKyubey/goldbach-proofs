import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_52 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 52).take 1) [] = true := by decide +kernel
private theorem c_53 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 53).take 1) [] = true := by decide +kernel
private theorem c_54 : checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 54).take 1) [] = true := by decide +kernel
private theorem c_55 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 55).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_13_ok : ∀ c ∈ (chunk16.certs.drop 52).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 52 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_52) (list_take_mem_split 53 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_53) (list_take_mem_split 54 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_54) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_55))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
