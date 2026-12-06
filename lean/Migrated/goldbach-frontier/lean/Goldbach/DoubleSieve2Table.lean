import Goldbach.DoubleSieve2Sign
import Goldbach.DoubleSieve2SignDataWords

/-!
# The two tables of the double sieve at `11/84` (module S2-data)

`dsTau2Minus` (minorant, `(X/4, X/2]`) and `dsTau2Plus` (majorant, `(X/2, X]`) are the final tables of
the 11/84 certificate (numerators over `10^8`, cells `336`, lowest cell `44`, level `190`, marks
of one to four primes), stored in the storage format of S2-core (`Goldbach/DoubleSieve2SignAuxCompute.lean`,
docstring of `Goldbach/DoubleSieve2Sign.lean`):

* `dsTau2Minus = DS2Sign.ds2TableOf DS2Sign.tabM1 DS2Sign.tabM2 DS2Sign.tabM3 DS2Sign.tabM4`,
* `dsTau2Plus = DS2Sign.ds2TableOf DS2Sign.tabP1 DS2Sign.tabP2 DS2Sign.tabP3 DS2Sign.tabP4`,

where the words `tabM1 … tabP4` are in `Goldbach/DoubleSieve2SignDataWords.lean` (no Mathlib import, so that
kernel computations on the tables stay light) and come from the certified 11/84 witness
(sha256 `89268868be3bc913d7da2e0b468ef038b8c5bd6feeae1ba4cda7aff62f328a2e`).

Theorems of this file (stable names, namespace `Goldbach`):

* `dsTau2Minus_eq`, `dsTau2Plus_eq` (by `rfl`: the unfolded storage form, for `ds2Num_single/pair/triple/quad`
  of `Goldbach/DoubleSieve2Sign.lean`),
* `ds2TableOK_dsTau2Minus : ds2TableOK dsTau2Minus`,
* `ds2TableOK_dsTau2Plus : ds2TableOK dsTau2Plus`.

The sign certificates `ds2SignMinus dsTau2Minus`, `ds2SignPlus dsTau2Plus` and the two overshoot mass bounds
are in `Goldbach/DoubleSieve2SignData.lean` (the shards `Goldbach/DoubleSieve2SignData*.lean`).
-/

namespace Goldbach

/-- The minorant table (for `W⁻` on `(X/4, X/2]`). -/
noncomputable def dsTau2Minus : DSTable :=
  DS2Sign.ds2TableOf DS2Sign.tabM1 DS2Sign.tabM2 DS2Sign.tabM3 DS2Sign.tabM4

/-- The majorant table (for `W⁺` on `(X/2, X]`). -/
noncomputable def dsTau2Plus : DSTable :=
  DS2Sign.ds2TableOf DS2Sign.tabP1 DS2Sign.tabP2 DS2Sign.tabP3 DS2Sign.tabP4

theorem dsTau2Minus_eq :
    dsTau2Minus = DS2Sign.ds2TableOf DS2Sign.tabM1 DS2Sign.tabM2 DS2Sign.tabM3 DS2Sign.tabM4 := rfl

theorem dsTau2Plus_eq :
    dsTau2Plus = DS2Sign.ds2TableOf DS2Sign.tabP1 DS2Sign.tabP2 DS2Sign.tabP3 DS2Sign.tabP4 := rfl

/-- The minorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds2TableOK_dsTau2Minus : ds2TableOK dsTau2Minus :=
  DS2Sign.ds2TableOK_of_storage _ _ _ _

/-- The majorant table has numerators of absolute value at most `5·10^8` (`|τ| ≤ 5` over `10^8`). -/
theorem ds2TableOK_dsTau2Plus : ds2TableOK dsTau2Plus :=
  DS2Sign.ds2TableOK_of_storage _ _ _ _

end Goldbach
