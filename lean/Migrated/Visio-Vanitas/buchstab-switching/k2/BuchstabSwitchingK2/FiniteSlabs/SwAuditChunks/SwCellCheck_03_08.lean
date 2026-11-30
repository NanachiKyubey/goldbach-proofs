import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_128 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 128).take 1) ((missIds_03.drop 128).take 1) = true := by decide +kernel
private theorem c_129 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 129).take 1) ((missIds_03.drop 129).take 1) = true := by decide +kernel
private theorem c_130 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 130).take 1) ((missIds_03.drop 130).take 1) = true := by decide +kernel
private theorem c_131 : checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 131).take 1) ((missIds_03.drop 131).take 1) = true := by decide +kernel

theorem swCellCheck_03_08_ok : ∀ c ∈ (chunk03.certs.drop 128).take 4, CellCheckValid inv128Val 3 c :=
  (list_take_mem_split 128 1 3 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_128) (list_take_mem_split 129 1 2 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_129) (list_take_mem_split 130 1 1 (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_130) (checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ c_131))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
