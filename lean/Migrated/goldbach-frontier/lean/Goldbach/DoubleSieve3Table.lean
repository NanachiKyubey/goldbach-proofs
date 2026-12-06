import Goldbach.DoubleSieve3Sign
import Goldbach.DoubleSieve3SignDataWords

/-!
# The two tables of the double sieve at `17/131` (module S2-data)

`dsTau3Minus` (minorant, `(X/4, X/2]`) and `dsTau3Plus` (majorant, `(X/2, X]`) are the final tables of
the 17/131 certificate (numerators over `10^8`, cells `524`, lowest cell `68`, level `296`, marks
of one to four primes), stored in the storage format of S2-core (`Goldbach/DoubleSieve3SignAuxCompute.lean`,
docstring of `Goldbach/DoubleSieve3Sign.lean`):

* `dsTau3Minus = DS3Sign.ds3TableOf DS3Sign.tabM1 DS3Sign.tabM2 DS3Sign.tabM3 DS3Sign.tabM4`,
* `dsTau3Plus = DS3Sign.ds3TableOf DS3Sign.tabP1 DS3Sign.tabP2 DS3Sign.tabP3 DS3Sign.tabP4`,

where the words `tabM1 … tabP4` are in `Goldbach/DoubleSieve3SignDataWords.lean` (no Mathlib import, so that
kernel computations on the tables stay light) and come from the certified 17/131 witness.

Theorems of this file (stable names, namespace `Goldbach`):

* `dsTau3Minus_eq`, `dsTau3Plus_eq` (by `rfl`: the unfolded storage form, for `ds3Num_single/pair/triple/quad`
  of `Goldbach/DoubleSieve3Sign.lean`),
* `ds3TableOK_dsTau3Minus : ds3TableOK dsTau3Minus`,
* `ds3TableOK_dsTau3Plus : ds3TableOK dsTau3Plus`.

The sign certificates `ds3SignMinus dsTau3Minus`, `ds3SignPlus dsTau3Plus` and the two overshoot mass bounds
are in `Goldbach/DoubleSieve3SignData.lean` (the shards `Goldbach/DoubleSieve3SignData*.lean`).
-/

namespace Goldbach

/-- The minorant table (for `W⁻` on `(X/4, X/2]`). -/
noncomputable def dsTau3Minus : DSTable :=
  DS3Sign.ds3TableOf DS3Sign.tabM1 DS3Sign.tabM2 DS3Sign.tabM3 DS3Sign.tabM4

/-- The majorant table (for `W⁺` on `(X/2, X]`). -/
noncomputable def dsTau3Plus : DSTable :=
  DS3Sign.ds3TableOf DS3Sign.tabP1 DS3Sign.tabP2 DS3Sign.tabP3 DS3Sign.tabP4

theorem dsTau3Minus_eq :
    dsTau3Minus = DS3Sign.ds3TableOf DS3Sign.tabM1 DS3Sign.tabM2 DS3Sign.tabM3 DS3Sign.tabM4 := rfl

theorem dsTau3Plus_eq :
    dsTau3Plus = DS3Sign.ds3TableOf DS3Sign.tabP1 DS3Sign.tabP2 DS3Sign.tabP3 DS3Sign.tabP4 := rfl

/-- The minorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds3TableOK_dsTau3Minus : ds3TableOK dsTau3Minus :=
  DS3Sign.ds3TableOK_of_storage _ _ _ _

/-- The majorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds3TableOK_dsTau3Plus : ds3TableOK dsTau3Plus :=
  DS3Sign.ds3TableOK_of_storage _ _ _ _

end Goldbach
