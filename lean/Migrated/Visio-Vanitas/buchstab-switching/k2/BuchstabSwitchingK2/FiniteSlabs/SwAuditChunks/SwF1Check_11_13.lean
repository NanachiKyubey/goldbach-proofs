import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_52 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 52).take 1) = true := by decide +kernel
private theorem c_53 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 53).take 1) = true := by decide +kernel
private theorem c_54 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 54).take 1) = true := by decide +kernel
private theorem c_55 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 55).take 1) = true := by decide +kernel

theorem swF1Check_11_13_ok : ∀ c ∈ (chunk11.certs.drop 52).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 52 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_52) (list_take_mem_split 53 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_53) (list_take_mem_split 54 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_54) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_55))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
