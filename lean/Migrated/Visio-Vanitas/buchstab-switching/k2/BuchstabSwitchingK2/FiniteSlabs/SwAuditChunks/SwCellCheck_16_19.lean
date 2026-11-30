import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_76 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 76).take 1) [] = true := by decide +kernel
private theorem c_77 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 77).take 1) [] = true := by decide +kernel
private theorem c_78 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 78).take 1) [] = true := by decide +kernel
private theorem c_79 : checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 79).take 1) [] = true := by decide +kernel

theorem swCellCheck_16_19_ok : ∀ c ∈ (chunk16.certs.drop 76).take 4, CellCheckValid inv128Val 16 c :=
  (list_take_mem_split 76 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_76) (list_take_mem_split 77 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_77) (list_take_mem_split 78 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_78) (checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_79))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
