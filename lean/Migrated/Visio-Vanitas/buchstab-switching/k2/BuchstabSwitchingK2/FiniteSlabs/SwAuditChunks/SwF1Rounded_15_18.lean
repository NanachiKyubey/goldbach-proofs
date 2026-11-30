import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_72 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 72).take 1) = true := by decide +kernel
private theorem c_73 : checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 73).take 1) = true := by decide +kernel

theorem swF1Rounded_15_18_ok : ∀ c ∈ (chunk15.certs.drop 72).take 2, CellSmoothedF1RoundedValid inv128Val 15 c :=
  (list_take_mem_split 72 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_72) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ c_73))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
