import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_64 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 64).take 1) = true := by decide +kernel
private theorem c_65 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 65).take 1) = true := by decide +kernel
private theorem c_66 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 66).take 1) = true := by decide +kernel
private theorem c_67 : checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 67).take 1) = true := by decide +kernel

theorem swF1Rounded_14_16_ok : ∀ c ∈ (chunk14.certs.drop 64).take 4, CellSmoothedF1RoundedValid inv128Val 14 c :=
  (list_take_mem_split 64 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_64) (list_take_mem_split 65 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_65) (list_take_mem_split 66 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_66) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_67))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
