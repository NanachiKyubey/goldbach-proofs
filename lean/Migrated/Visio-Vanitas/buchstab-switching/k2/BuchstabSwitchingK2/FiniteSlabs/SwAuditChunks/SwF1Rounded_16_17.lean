import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_68 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 68).take 1) = true := by decide +kernel
private theorem c_69 : checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 69).take 1) = true := by decide +kernel
private theorem c_70 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 70).take 1) = true := by decide +kernel
private theorem c_71 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 71).take 1) = true := by decide +kernel

theorem swF1Rounded_16_17_ok : ∀ c ∈ (chunk16.certs.drop 68).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 68 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_68) (list_take_mem_split 69 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_69) (list_take_mem_split 70 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_70) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_71))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
