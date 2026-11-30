import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_44 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 44).take 1) = true := by decide +kernel
private theorem c_45 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 45).take 1) = true := by decide +kernel
private theorem c_46 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 46).take 1) = true := by decide +kernel
private theorem c_47 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 47).take 1) = true := by decide +kernel

theorem swF1Rounded_16_11_ok : ∀ c ∈ (chunk16.certs.drop 44).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 44 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_44) (list_take_mem_split 45 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_45) (list_take_mem_split 46 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_46) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_47))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
