import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 32).take 1) [] = true := by decide +kernel
private theorem c_33 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 33).take 1) [] = true := by decide +kernel
private theorem c_34 : checkCellSlice inv128Val 17 1 2 ((chunk17.certs.drop 34).take 1) [] = true := by decide +kernel

theorem swCellCheck_17_02_ok : ∀ c ∈ (chunk17.certs.drop 32).take 3, CellCheckValid inv128Val 17 c :=
  (list_take_mem_split 32 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_32) (list_take_mem_split 33 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_33) (checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_34)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
