import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_100 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 100).take 1) = true := by decide +kernel
private theorem c_101 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 101).take 1) = true := by decide +kernel
private theorem c_102 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 102).take 1) = true := by decide +kernel
private theorem c_103 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 103).take 1) = true := by decide +kernel

theorem swF1Check_11_25_ok : ∀ c ∈ (chunk11.certs.drop 100).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 100 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_100) (list_take_mem_split 101 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_101) (list_take_mem_split 102 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_102) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_103))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
