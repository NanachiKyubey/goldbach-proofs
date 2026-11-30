import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_112 : checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 112).take 1) ((missIds_02.drop 112).take 1) = true := by decide +kernel
private theorem c_113 : checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 113).take 1) ((missIds_02.drop 113).take 1) = true := by decide +kernel
private theorem c_114 : checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 114).take 1) ((missIds_02.drop 114).take 1) = true := by decide +kernel
private theorem c_115 : checkCellSlice inv128Val 2 32 32 ((chunk02.certs.drop 115).take 1) ((missIds_02.drop 115).take 1) = true := by decide +kernel
private theorem c_116 : checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 116).take 1) ((missIds_02.drop 116).take 1) = true := by decide +kernel
private theorem c_117 : checkCellSlice inv128Val 2 64 32 ((chunk02.certs.drop 117).take 1) ((missIds_02.drop 117).take 1) = true := by decide +kernel

theorem swCellCheck_02_07_ok : ∀ c ∈ (chunk02.certs.drop 112).take 6, CellCheckValid inv128Val 2 c :=
  (list_take_mem_split 112 1 5 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_112) (list_take_mem_split 113 1 4 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_113) (list_take_mem_split 114 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_114) (list_take_mem_split 115 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_115) (list_take_mem_split 116 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_116) (checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ c_117))))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
