import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_84 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 84).take 1) = true := by decide +kernel
private theorem c_85 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 85).take 1) = true := by decide +kernel
private theorem c_86 : checkCellF1RoundedSlice inv128Val 13 8 8 ((chunk13.certs.drop 86).take 1) = true := by decide +kernel

theorem swF1Rounded_13_21_ok : ∀ c ∈ (chunk13.certs.drop 84).take 3, CellSmoothedF1RoundedValid inv128Val 13 c :=
  (list_take_mem_split 84 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_84) (list_take_mem_split 85 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_85) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_86)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
