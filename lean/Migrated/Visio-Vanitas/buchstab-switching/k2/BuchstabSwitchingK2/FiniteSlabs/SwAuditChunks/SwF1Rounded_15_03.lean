import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_12 : checkCellF1RoundedSlice inv128Val 15 8 8 ((chunk15.certs.drop 12).take 1) = true := by decide +kernel
private theorem c_13 : checkCellF1RoundedSlice inv128Val 15 8 8 ((chunk15.certs.drop 13).take 1) = true := by decide +kernel
private theorem c_14 : checkCellF1RoundedSlice inv128Val 15 8 8 ((chunk15.certs.drop 14).take 1) = true := by decide +kernel
private theorem c_15 : checkCellF1RoundedSlice inv128Val 15 8 8 ((chunk15.certs.drop 15).take 1) = true := by decide +kernel

theorem swF1Rounded_15_03_ok : ∀ c ∈ (chunk15.certs.drop 12).take 4, CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 12 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_12) (list_take_mem_split 13 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_13) (list_take_mem_split 14 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_14) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_15))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
