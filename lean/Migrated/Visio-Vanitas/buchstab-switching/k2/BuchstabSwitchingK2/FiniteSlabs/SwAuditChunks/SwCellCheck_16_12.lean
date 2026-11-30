import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 48).take 1) [] = true := by decide +kernel
private theorem c_49 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 49).take 1) [] = true := by decide +kernel
private theorem c_50 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 50).take 1) [] = true := by decide +kernel
private theorem c_51 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 51).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_12_ok : ∀ c ∈ (chunk16.certs.drop 48).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 48 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_48) (list_take_mem_split 49 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_49) (list_take_mem_split 50 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_50) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_51))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
