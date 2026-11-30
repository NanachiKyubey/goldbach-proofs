import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_20 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 20).take 1) = true := by decide +kernel
private theorem c_21 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 21).take 1) = true := by decide +kernel
private theorem c_22 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 22).take 1) = true := by decide +kernel
private theorem c_23 : checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 23).take 1) = true := by decide +kernel

theorem swF1Rounded_16_05_ok : ∀ c ∈ (chunk16.certs.drop 20).take 4, CellSmoothedF1RoundedValid inv128Val 16 c :=
  (list_take_mem_split 20 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_20) (list_take_mem_split 21 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_21) (list_take_mem_split 22 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_22) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ c_23))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
