import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_88 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 88).take 1) = true := by decide +kernel
private theorem c_89 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 89).take 1) = true := by decide +kernel
private theorem c_90 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 90).take 1) = true := by decide +kernel
private theorem c_91 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 91).take 1) = true := by decide +kernel

theorem swF1Check_11_22_ok : ∀ c ∈ (chunk11.certs.drop 88).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 88 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_88) (list_take_mem_split 89 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_89) (list_take_mem_split 90 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_90) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_91))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
