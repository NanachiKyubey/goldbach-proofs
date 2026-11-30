import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_72 : checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 72).take 1) = true := by decide +kernel
private theorem c_73 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 73).take 1) = true := by decide +kernel
private theorem c_74 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 74).take 1) = true := by decide +kernel
private theorem c_75 : checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 75).take 1) = true := by decide +kernel

theorem swF1Rounded_16_18_ok : ∀ c ∈ (chunk16.certs.drop 72).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 72 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_72) (list_take_mem_split 73 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_73) (list_take_mem_split 74 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_74) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_75))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
