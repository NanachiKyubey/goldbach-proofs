import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_68 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 68).take 1) = true := by decide +kernel
private theorem c_69 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 69).take 1) = true := by decide +kernel
private theorem c_70 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 70).take 1) = true := by decide +kernel
private theorem c_71 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 71).take 1) = true := by decide +kernel

theorem swF1Check_11_17_ok : ∀ c ∈ (chunk11.certs.drop 68).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 68 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_68) (list_take_mem_split 69 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_69) (list_take_mem_split 70 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_70) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_71))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
