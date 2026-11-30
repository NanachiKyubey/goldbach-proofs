import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_0 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 0).take 1) = true := by decide +kernel
private theorem c_1 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 1).take 1) = true := by decide +kernel
private theorem c_2 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 2).take 1) = true := by decide +kernel
private theorem c_3 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 3).take 1) = true := by decide +kernel

theorem swF1Check_11_00_ok : ∀ c ∈ (chunk11.certs.drop 0).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 0 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_0) (list_take_mem_split 1 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_1) (list_take_mem_split 2 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_2) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_3))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
