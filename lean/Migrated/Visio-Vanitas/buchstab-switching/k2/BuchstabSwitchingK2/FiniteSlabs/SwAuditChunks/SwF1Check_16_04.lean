import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_16 : checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 16).take 1) = true := by decide +kernel
private theorem c_17 : checkCellF1Slice inv128Val 16 4 8 ((chunk16.certs.drop 17).take 1) = true := by decide +kernel
private theorem c_18 : checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 18).take 1) = true := by decide +kernel
private theorem c_19 : checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 19).take 1) = true := by decide +kernel

theorem swF1Check_16_04_ok : ∀ c ∈ (chunk16.certs.drop 16).take 4, CellSmoothedF1Valid inv128Val 16 c :=
  (list_take_mem_split 16 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_16) (list_take_mem_split 17 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 7) ⟨32, rfl⟩ ⟨16, rfl⟩ c_17) (list_take_mem_split 18 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_18) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_19))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
