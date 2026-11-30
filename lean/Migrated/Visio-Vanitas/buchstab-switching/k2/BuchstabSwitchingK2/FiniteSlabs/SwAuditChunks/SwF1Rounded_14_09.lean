import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_36 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 36).take 1) = true := by decide +kernel
private theorem c_37 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 37).take 1) = true := by decide +kernel
private theorem c_38 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 38).take 1) = true := by decide +kernel
private theorem c_39 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 39).take 1) = true := by decide +kernel

theorem swF1Rounded_14_09_ok : ∀ c ∈ (chunk14.certs.drop 36).take 4, CellSmoothedF1RoundedValid inv128Val 14 c :=
  (list_take_mem_split 36 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_36) (list_take_mem_split 37 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_37) (list_take_mem_split 38 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_38) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_39))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
