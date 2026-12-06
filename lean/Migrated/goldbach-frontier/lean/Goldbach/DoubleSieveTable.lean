import Goldbach.DoubleSieveSign
import Goldbach.DoubleSieveSignDataWords

/-!
# The two tables of the double sieve (module S-data)

`dsTauMinus` (minorant, `(X/4, X/2]`) and `dsTauPlus` (majorant, `(X/2, X]`) are the final tables
of the 2/15 double-sieve certificate (numerators over `10^4`, cells `300`, lowest cell `40`, level
`170`), stored in the storage format of S-core (`Goldbach/DoubleSieveSignAuxCompute.lean`):

* `dsTauMinus = DSSign.dsTableOf DSData.tabM1 DSData.tabM2 DSData.tabM3`,
* `dsTauPlus = DSSign.dsTableOf DSData.tabP1 DSData.tabP2 DSData.tabP3`,

where the words `tabM1 … tabP3` are in `Goldbach/DoubleSieveSignDataWords.lean` (no Mathlib import,
so that kernel computations on the tables stay light) and come from the certified 2/15 tables
(sha256 `f99f5d89…8d12` and `d834e3b4…aa90`).

Theorems of this file (stable names):

* `Goldbach.dsTableOK_dsTauMinus : dsTableOK dsTauMinus`,
* `Goldbach.dsTableOK_dsTauPlus : dsTableOK dsTauPlus`.

The sign certificates `dsSignMinus dsTauMinus`, `dsSignPlus dsTauPlus` and the overshoot mass bound
are in `Goldbach/DoubleSieveSignData.lean` (the sign shards `Goldbach/DoubleSieveSignData*.lean`).
-/

namespace Goldbach

/-- The minorant table (for `W⁻` on `(X/4, X/2]`). -/
noncomputable def dsTauMinus : DSTable :=
  DSSign.dsTableOf DSData.tabM1 DSData.tabM2 DSData.tabM3

/-- The majorant table (for `W⁺` on `(X/2, X]`). -/
noncomputable def dsTauPlus : DSTable :=
  DSSign.dsTableOf DSData.tabP1 DSData.tabP2 DSData.tabP3

theorem dsTauMinus_eq :
    dsTauMinus = DSSign.dsTableOf DSData.tabM1 DSData.tabM2 DSData.tabM3 := rfl

theorem dsTauPlus_eq :
    dsTauPlus = DSSign.dsTableOf DSData.tabP1 DSData.tabP2 DSData.tabP3 := rfl

/-- The minorant table has numerators of absolute value at most `4·10^4`. -/
theorem dsTableOK_dsTauMinus : dsTableOK dsTauMinus :=
  DSSign.dsTableOK_of_storage _ _ _

/-- The majorant table has numerators of absolute value at most `4·10^4`. -/
theorem dsTableOK_dsTauPlus : dsTableOK dsTauPlus :=
  DSSign.dsTableOK_of_storage _ _ _

end Goldbach
