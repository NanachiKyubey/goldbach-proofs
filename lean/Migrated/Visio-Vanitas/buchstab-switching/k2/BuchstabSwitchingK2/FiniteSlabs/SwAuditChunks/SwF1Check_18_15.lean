import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_15 : checkCellF1Slice inv128Val 18 1 16 ((chunk18.certs.drop 15).take 1) = true := by decide +kernel

theorem swF1Check_18_15_ok : ∀ c ∈ (chunk18.certs.drop 15).take 1, CellSmoothedF1Valid inv128Val 18 c :=
  (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 15) ⟨128, rfl⟩ ⟨8, rfl⟩ c_15)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
