import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_80 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 80).take 1) = true := by decide +kernel
private theorem c_81 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 81).take 1) = true := by decide +kernel
private theorem c_82 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 82).take 1) = true := by decide +kernel
private theorem c_83 : checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 83).take 1) = true := by decide +kernel

theorem swF1Check_11_20_ok : ∀ c ∈ (chunk11.certs.drop 80).take 4, CellSmoothedF1Valid inv128Val 11 c :=
  (list_take_mem_split 80 1 3 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_80) (list_take_mem_split 81 1 2 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_81) (list_take_mem_split 82 1 1 (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_82) (checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ c_83))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
