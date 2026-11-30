import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_92 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 92).take 1) = true := by decide +kernel
private theorem c_93 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 93).take 1) = true := by decide +kernel
private theorem c_94 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 94).take 1) = true := by decide +kernel

theorem swF1Rounded_12_23_ok : ∀ c ∈ (chunk12.certs.drop 92).take 3, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 92 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_92) (list_take_mem_split 93 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_93) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_94)))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
