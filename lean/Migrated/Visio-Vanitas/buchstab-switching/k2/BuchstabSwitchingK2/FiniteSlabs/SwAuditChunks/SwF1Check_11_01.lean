import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_4 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 4).take 1) = true := by decide +kernel
private theorem c_5 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 5).take 1) = true := by decide +kernel
private theorem c_6 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 6).take 1) = true := by decide +kernel
private theorem c_7 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 7).take 1) = true := by decide +kernel

theorem swF1Check_11_01_ok : ∀ c ∈ (chunk11.certs.drop 4).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 4 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_4) (list_take_mem_split 5 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_5) (list_take_mem_split 6 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_6) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_7))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
