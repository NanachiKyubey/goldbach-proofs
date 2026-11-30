/-
Copyright (c) 2026 Ember Edison <NanachiKyubey@users.noreply.github.com>.
Released under the Apache License 2.0 license as described in the file LICENSE.
Authored by: Ember Edison <NanachiKyubey@users.noreply.github.com>
Co-authored by: MiniMax <model@minimax.io>
-/
import BuchstabSwitchingK2.External.FiniteVerification.SmallEven
import TernaryGoldbach.MainTheorems

/-!
# Bridge: k2's finite two-prime premise ⟶ calr3's `BinaryGoldbachInput`

`calr3/ternary-goldbach` takes `BinaryGoldbachInput` — binary Goldbach verified up to `4·10¹⁸`
(Oliveira e Silva, Herzog, Pardi, *Math. Comp.* **83** (2014)) — as an explicit hypothesis.
`Visio-Vanitas/buchstab-switching` k2 needs the **same** external computation and states it as
`BuchstabSwitchingK2.External.SmallEvenPremise`
(`BuchstabSwitchingK2/External/FiniteVerification/SmallEven.lean`):

```
∀ N : ℕ, Even N → 4 ≤ N → N < finiteCutoff → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N
```

with `finiteCutoff := 4 * 10 ^ 18`. So one external certificate can feed both developments; this file
is the conversion. Two shape differences are handled here:

* k2 writes the bound **strictly** (`N < finiteCutoff`) because its cutoff is the start of the
  certified slab interval, whereas `BinaryGoldbachUpTo` is `n ≤ N`. The single endpoint
  `n = 4·10¹⁸` is therefore taken as a separate hypothesis `hEnd` — it is covered by the same
  published computation ("all even numbers not larger than `4·10¹⁸`").
* `Nat.Prime p` (k2) and `p.Prime` (calr3) are the same proposition, so the bodies are defeq.

k2 additionally proves the fragment `[4, 200)` in its own kernel, with no `native_decide`
(`BuchstabSwitchingK2.External.CitedPremises.smallEven_below_200`), and reduces the rest of the
interval to `SmallEvenRangePremise 200 finiteCutoff` (`finiteSmallEven_of_tail`); neither is needed
for this bridge, which consumes the full premise directly.
-/

namespace TernaryGoldbach

/-- calr3's `BinaryGoldbachInput` from k2's finite two-prime premise, plus the endpoint
`n = 4·10¹⁸` that k2's strict bound does not cover. -/
theorem binaryGoldbachInput_of_k2SmallEven
    (hSmall : BuchstabSwitchingK2.External.SmallEvenPremise)
    (hEnd : IsSumOfTwoPrimes (4 * 10 ^ 18)) :
    BinaryGoldbachInput := by
  intro n hEven h4 hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · simpa [IsSumOfTwoPrimes, BuchstabSwitchingK2.External.finiteCutoff] using hSmall n hEven h4 hlt
  · exact hEnd

/-- The endpoint-free variant: if the external certificate is stated with `≤` (as in the paper),
it converts directly. -/
theorem binaryGoldbachInput_of_k2SmallEvenLe
    (hSmall : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N) :
    BinaryGoldbachInput :=
  fun n hEven h4 hle ↦ hSmall n hEven h4 hle

end TernaryGoldbach

#print axioms TernaryGoldbach.binaryGoldbachInput_of_k2SmallEven
#print axioms TernaryGoldbach.binaryGoldbachInput_of_k2SmallEvenLe
