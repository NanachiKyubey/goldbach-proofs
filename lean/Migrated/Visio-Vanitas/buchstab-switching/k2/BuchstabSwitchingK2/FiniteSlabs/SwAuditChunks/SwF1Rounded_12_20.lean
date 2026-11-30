import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_80 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 80).take 1) = true := by decide +kernel
private theorem c_81 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 81).take 1) = true := by decide +kernel
private theorem c_82 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 82).take 1) = true := by decide +kernel
private theorem c_83 : checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 83).take 1) = true := by decide +kernel

theorem swF1Rounded_12_20_ok : ∀ c ∈ (chunk12.certs.drop 80).take 4, CellSmoothedF1RoundedValid inv128Val 12 c :=
  (list_take_mem_split 80 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_80) (list_take_mem_split 81 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_81) (list_take_mem_split 82 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_82) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ c_83))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
