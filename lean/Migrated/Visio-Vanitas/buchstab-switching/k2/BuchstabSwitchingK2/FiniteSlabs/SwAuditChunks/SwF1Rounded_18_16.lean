import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_16 : checkCellF1RoundedSlice inv128Val 18 1 16 ((chunk18.certs.drop 16).take 1) = true := by decide +kernel

theorem swF1Rounded_18_16_ok : ∀ c ∈ (chunk18.certs.drop 16).take 1, CellSmoothedF1RoundedValid inv128Val 18 c :=
  (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ c_16)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
