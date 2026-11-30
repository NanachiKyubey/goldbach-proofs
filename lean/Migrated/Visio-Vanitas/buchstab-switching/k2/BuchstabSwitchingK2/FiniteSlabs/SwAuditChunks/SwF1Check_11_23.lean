import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_92 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 92).take 1) = true := by decide +kernel
private theorem c_93 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 93).take 1) = true := by decide +kernel
private theorem c_94 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 94).take 1) = true := by decide +kernel
private theorem c_95 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 95).take 1) = true := by decide +kernel

theorem swF1Check_11_23_ok : ∀ c ∈ (chunk11.certs.drop 92).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 92 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_92) (list_take_mem_split 93 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_93) (list_take_mem_split 94 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_94) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_95))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
