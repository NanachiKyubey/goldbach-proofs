import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_12 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 12).take 1) = true := by decide +kernel
private theorem c_13 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 13).take 1) = true := by decide +kernel
private theorem c_14 : checkCellF1Slice inv128Val 11 16 16 ((chunk11.certs.drop 14).take 1) = true := by decide +kernel
private theorem c_15 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 15).take 1) = true := by decide +kernel

theorem swF1Check_11_03_ok : ∀ c ∈ (chunk11.certs.drop 12).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 12 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_12) (list_take_mem_split 13 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_13) (list_take_mem_split 14 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ c_14) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_15))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
