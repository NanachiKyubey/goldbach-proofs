import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_88 : checkCellF1RoundedSlice inv128Val 16 2 2 ((chunk16.certs.drop 88).take 1) = true := by decide +kernel
private theorem c_89 : checkCellF1RoundedSlice inv128Val 16 2 2 ((chunk16.certs.drop 89).take 1) = true := by decide +kernel

theorem swF1Rounded_16_22_ok : ∀ c ∈ (chunk16.certs.drop 88).take 2, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 88 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ c_88) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ c_89))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
