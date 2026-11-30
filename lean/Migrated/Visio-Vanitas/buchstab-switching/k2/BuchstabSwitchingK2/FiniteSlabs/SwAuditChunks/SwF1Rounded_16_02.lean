import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_8 : checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 8).take 1) = true := by decide +kernel
private theorem c_9 : checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 9).take 1) = true := by decide +kernel
private theorem c_10 : checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 10).take 1) = true := by decide +kernel
private theorem c_11 : checkCellF1RoundedSlice inv128Val 16 4 8 ((chunk16.certs.drop 11).take 1) = true := by decide +kernel

theorem swF1Rounded_16_02_ok : ∀ c ∈ (chunk16.certs.drop 8).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 8 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_8) (list_take_mem_split 9 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_9) (list_take_mem_split 10 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_10) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_11))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
