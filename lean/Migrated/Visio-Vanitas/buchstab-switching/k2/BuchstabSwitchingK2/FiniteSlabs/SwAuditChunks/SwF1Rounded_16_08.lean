import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_32 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 32).take 1) = true := by decide +kernel
private theorem c_33 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 33).take 1) = true := by decide +kernel
private theorem c_34 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 34).take 1) = true := by decide +kernel
private theorem c_35 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 35).take 1) = true := by decide +kernel

theorem swF1Rounded_16_08_ok : ∀ c ∈ (chunk16.certs.drop 32).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 32 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_32) (list_take_mem_split 33 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_33) (list_take_mem_split 34 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_34) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_35))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
