import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 4).take 1) [] = true := by decide +kernel
private theorem c_5 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 5).take 1) [] = true := by decide +kernel
private theorem c_6 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 6).take 1) [] = true := by decide +kernel
private theorem c_7 : checkCellSlice inv128Val 16 4 4 ((chunk16.certs.drop 7).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_01_ok : ∀ c ∈ (chunk16.certs.drop 4).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 4 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_6) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 3) ⟨32, rfl⟩ ⟨32, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
