import Goldbach.LinnikSeriesAuxMod105

/-!
# Module 5T, part 1: the kernel certificate for k = 5, 3 modulo 105

The integer form of the signed orbit mean `joint5`, with the K = 4 tables `LkG.tab` and the
combined numerator `LkG.jointW` (generic in `k`):
`joint5 n = (400 W₅ - 6192 W₃) / 1492992000` with `W_k = jointW k (n % 105)`.
The check is `400 W₅ - 6192 W₃ ≥ 1915526496 = 1492992000 · jointMin5` on all 105 residues,
with equality at residue 21 (`W₅(21) = 5349765`, `W₃(21) = 36237`).
-/

namespace Goldbach.Lk5T

open Goldbach.LkG

/-- The kernel-checked certificate for `k = 5, 3`: all 105 residues. -/
theorem jointW5_check : (List.range 105).all (fun r =>
    decide (6192 * jointW 3 r + 1915526496 ≤ 400 * jointW 5 r)) = true := by
  decide +kernel

/-- Equality at residue 21. -/
theorem jointW5_21 : 400 * jointW 5 21 = 6192 * jointW 3 21 + 1915526496 := by
  decide +kernel

lemma jointW5_le (r : ℕ) (hr : r < 105) :
    6192 * jointW 3 r + 1915526496 ≤ 400 * jointW 5 r := by
  have h := jointW5_check
  rw [List.all_eq_true] at h
  have := h r (List.mem_range.mpr hr)
  simpa using this

end Goldbach.Lk5T
