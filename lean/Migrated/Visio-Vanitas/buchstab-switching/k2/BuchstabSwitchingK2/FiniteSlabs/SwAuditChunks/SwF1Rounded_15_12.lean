import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_48 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 48).take 1) = true := by decide +kernel
private theorem c_49 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 49).take 1) = true := by decide +kernel
private theorem c_50 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 50).take 1) = true := by decide +kernel
private theorem c_51 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 51).take 1) = true := by decide +kernel

theorem swF1Rounded_15_12_ok : ∀ c ∈ (chunk15.certs.drop 48).take 4, CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 48 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_48) (list_take_mem_split 49 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_49) (list_take_mem_split 50 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_50) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_51))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
