import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_84 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 84).take 1) = true := by decide +kernel
private theorem c_85 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 85).take 1) = true := by decide +kernel
private theorem c_86 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 86).take 1) = true := by decide +kernel
private theorem c_87 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 87).take 1) = true := by decide +kernel

theorem swF1Rounded_16_21_ok : ∀ c ∈ (chunk16.certs.drop 84).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 84 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_84) (list_take_mem_split 85 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_85) (list_take_mem_split 86 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_86) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_87))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
