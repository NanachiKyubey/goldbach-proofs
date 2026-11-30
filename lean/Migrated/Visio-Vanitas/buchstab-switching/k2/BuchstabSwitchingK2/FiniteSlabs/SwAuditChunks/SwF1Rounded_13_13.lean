import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_52 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 52).take 1) = true := by decide +kernel
private theorem c_53 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 53).take 1) = true := by decide +kernel
private theorem c_54 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 54).take 1) = true := by decide +kernel
private theorem c_55 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 55).take 1) = true := by decide +kernel

theorem swF1Rounded_13_13_ok : ∀ c ∈ (chunk13.certs.drop 52).take 4, CellSmoothedF1RoundedValid inv128Val 13 c :=
  (list_take_mem_split 52 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_52) (list_take_mem_split 53 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_53) (list_take_mem_split 54 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_54) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_55))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
