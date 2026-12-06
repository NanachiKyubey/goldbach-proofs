import Goldbach.DoubleSieve4Sign
import Goldbach.DoubleSieve4SignDataWords

/-!
# The two tables of the double sieve at `83/641` (module S2-data)

`dsTau4Minus` (minorant, `(X/4, X/2]`) and `dsTau4Plus` (majorant, `(X/2, X]`) are the final tables of
the 83/641 certificate (numerators over `10^8`, cells `641`, lowest cell `83`, level `362`, marks
of one to four primes), stored in the storage format of S2-core (`Goldbach/DoubleSieve4SignAuxCompute.lean`,
docstring of `Goldbach/DoubleSieve4Sign.lean`):

* `dsTau4Minus = DS4Sign.ds4TableOf DS4Sign.tabM1 DS4Sign.tabM2 DS4Sign.tabM3 DS4Sign.tabM4`,
* `dsTau4Plus = DS4Sign.ds4TableOf DS4Sign.tabP1 DS4Sign.tabP2 DS4Sign.tabP3 DS4Sign.tabP4`,

where the words `tabM1 … tabP4` are in `Goldbach/DoubleSieve4SignDataWords.lean` (no Mathlib import, so that
kernel computations on the tables stay light) and come from the certified 83/641 witness
(SHA-256 `255995aaf253265c379abe510c99f27bca0d9ca04c2cdc8c31b0c80519c07502`).

Theorems of this file (stable names, namespace `Goldbach`):

* `dsTau4Minus_eq`, `dsTau4Plus_eq` (by `rfl`: the unfolded storage form, for `ds4Num_single/pair/triple/quad`
  of `Goldbach/DoubleSieve4Sign.lean`),
* `ds4TableOK_dsTau4Minus : ds4TableOK dsTau4Minus`,
* `ds4TableOK_dsTau4Plus : ds4TableOK dsTau4Plus`.

The sign certificates `ds4SignMinus dsTau4Minus`, `ds4SignPlus dsTau4Plus` and the two overshoot mass bounds
are in `Goldbach/DoubleSieve4SignData.lean` (the shards `Goldbach/DoubleSieve4SignData*.lean`).
-/

namespace Goldbach

/-- The minorant table (for `W⁻` on `(X/4, X/2]`). -/
noncomputable def dsTau4Minus : DSTable :=
  DS4Sign.ds4TableOf DS4Sign.tabM1 DS4Sign.tabM2 DS4Sign.tabM3 DS4Sign.tabM4

/-- The majorant table (for `W⁺` on `(X/2, X]`). -/
noncomputable def dsTau4Plus : DSTable :=
  DS4Sign.ds4TableOf DS4Sign.tabP1 DS4Sign.tabP2 DS4Sign.tabP3 DS4Sign.tabP4

theorem dsTau4Minus_eq :
    dsTau4Minus = DS4Sign.ds4TableOf DS4Sign.tabM1 DS4Sign.tabM2 DS4Sign.tabM3 DS4Sign.tabM4 := rfl

theorem dsTau4Plus_eq :
    dsTau4Plus = DS4Sign.ds4TableOf DS4Sign.tabP1 DS4Sign.tabP2 DS4Sign.tabP3 DS4Sign.tabP4 := rfl

/-- The minorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds4TableOK_dsTau4Minus : ds4TableOK dsTau4Minus :=
  DS4Sign.ds4TableOK_of_storage _ _ _ _

/-- The majorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds4TableOK_dsTau4Plus : ds4TableOK dsTau4Plus :=
  DS4Sign.ds4TableOK_of_storage _ _ _ _

end Goldbach
