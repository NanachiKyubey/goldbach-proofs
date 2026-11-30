import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_20 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 20).take 1) = true := by decide +kernel
private theorem c_21 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 21).take 1) = true := by decide +kernel
private theorem c_22 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 22).take 1) = true := by decide +kernel
private theorem c_23 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 23).take 1) = true := by decide +kernel

theorem swF1Check_11_05_ok : ∀ c ∈ (chunk11.certs.drop 20).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 20 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_20) (list_take_mem_split 21 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_21) (list_take_mem_split 22 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_22) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_23))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
