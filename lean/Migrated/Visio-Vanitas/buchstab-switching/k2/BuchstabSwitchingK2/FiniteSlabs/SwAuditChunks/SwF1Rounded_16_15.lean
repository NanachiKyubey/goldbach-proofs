import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_60 : checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 60).take 1) = true := by decide +kernel
private theorem c_61 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 61).take 1) = true := by decide +kernel
private theorem c_62 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 62).take 1) = true := by decide +kernel
private theorem c_63 : checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 63).take 1) = true := by decide +kernel

theorem swF1Rounded_16_15_ok : ∀ c ∈ (chunk16.certs.drop 60).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 60 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_60) (list_take_mem_split 61 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_61) (list_take_mem_split 62 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_62) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ c_63))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
