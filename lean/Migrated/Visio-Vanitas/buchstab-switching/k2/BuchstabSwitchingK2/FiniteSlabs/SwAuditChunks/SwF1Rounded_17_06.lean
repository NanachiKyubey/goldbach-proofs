import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem c_24 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 24).take 1) = true := by decide +kernel
private theorem c_25 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 25).take 1) = true := by decide +kernel
private theorem c_26 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 26).take 1) = true := by decide +kernel
private theorem c_27 : checkCellF1RoundedSlice inv128Val 17 1 2 ((chunk17.certs.drop 27).take 1) = true := by decide +kernel

theorem swF1Rounded_17_06_ok : ∀ c ∈ (chunk17.certs.drop 24).take 4, CellSmoothedF1RoundedValid inv128Val 17 c :=
  (list_take_mem_split 24 1 3 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_24) (list_take_mem_split 25 1 2 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_25) (list_take_mem_split 26 1 1 (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_26) (checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ c_27))))

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
