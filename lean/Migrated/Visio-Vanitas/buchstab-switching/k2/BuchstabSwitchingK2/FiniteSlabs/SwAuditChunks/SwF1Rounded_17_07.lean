import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_28 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 28).take 1) = true := by decide +kernel
private theorem c_29 : checkCellF1RoundedSlice inv128Val 17 2 2 ((chunk17.certs.drop 29).take 1) = true := by decide +kernel
private theorem c_30 : checkCellF1RoundedSlice inv128Val 17 2 2 ((chunk17.certs.drop 30).take 1) = true := by decide +kernel
private theorem c_31 : checkCellF1RoundedSlice inv128Val 17 2 2 ((chunk17.certs.drop 31).take 1) = true := by decide +kernel

theorem swF1Rounded_17_07_ok : ∀ c ∈ (chunk17.certs.drop 28).take 4, CellSmoothedF1RoundedValid inv128Val 17 c :=
  (list_take_mem_split 28 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_28) (list_take_mem_split 29 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ c_29) (list_take_mem_split 30 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ c_30) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1) ⟨64, rfl⟩ ⟨64, rfl⟩ c_31))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
