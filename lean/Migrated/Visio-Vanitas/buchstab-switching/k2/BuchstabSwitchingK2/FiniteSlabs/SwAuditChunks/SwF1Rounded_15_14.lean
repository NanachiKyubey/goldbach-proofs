import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_56 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 56).take 1) = true := by decide +kernel
private theorem c_57 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 57).take 1) = true := by decide +kernel
private theorem c_58 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 58).take 1) = true := by decide +kernel
private theorem c_59 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 59).take 1) = true := by decide +kernel

theorem swF1Rounded_15_14_ok : ∀ c ∈ (chunk15.certs.drop 56).take 4, CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 56 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_56) (list_take_mem_split 57 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_57) (list_take_mem_split 58 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_58) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_59))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
