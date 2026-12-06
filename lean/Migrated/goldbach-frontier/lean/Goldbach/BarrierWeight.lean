import Goldbach.BarrierDefs

/-!
# B2a: every realization of the dilution weight is an admissible mimic with no pair at `N`

`barrier_weight_basic_of : barrier_weight_basic` (basic weight bounds).
For every `N` and every choice function `σ : Fin N → Fin 6`, `barrierWeight N σ`

* is supported on the primes `p < N`,
* satisfies `0 ≤ w p ≤ 3 log p = 3 Λ₁ p`,
* has no Goldbach pair at `N`: if `a + b = N` and both `w a`, `w b` are nonzero, then `a`, `b` are both
  paired with the same index `min a b`, `a ≠ b` because `2a ≠ N`, and the smaller member needs
  `σ(min a b) % 3 = 0` while the larger needs `σ(min a b) % 3 = 1`, a contradiction.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace BarrierWeightAux

/-- `Λ₁ ≥ 0`. -/
lemma primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_refl 0

/-- On a prime, `Λ₁ n = log n`. -/
lemma primeLog_of_prime {n : ℕ} (h : n.Prime) : primeLog n = Real.log n := by
  unfold primeLog
  rw [if_pos h]

/-- A nonzero weight forces `n` to be a random prime below `N`: `n < N`, `n` prime, `2n ≠ N`. -/
lemma support_of_ne_zero {N : ℕ} {σ : Fin N → Fin 6} {n : ℕ}
    (h : barrierWeight N σ n ≠ 0) : n < N ∧ n.Prime ∧ 2 * n ≠ N := by
  by_contra hc
  apply h
  unfold barrierWeight
  rw [if_neg hc]

/-- A nonzero weight at a paired prime (`N - n` prime) forces the correct residue of the choice
read at the smaller member `min n (N - n)`. -/
lemma paired_of_ne_zero {N : ℕ} {σ : Fin N → Fin 6} {n : ℕ}
    (h : barrierWeight N σ n ≠ 0) (hp : (N - n).Prime) :
    barrierChoice N σ (min n (N - n)) % 3 = (if n ≤ N - n then 0 else 1) := by
  have hs := support_of_ne_zero h
  by_contra hc
  apply h
  unfold barrierWeight
  rw [if_pos hs, if_pos hp, if_neg hc]

end BarrierWeightAux

open BarrierWeightAux

/-- **B2a.** Every realization of the random dilution is an admissible mimic with no pair at `N`. -/
theorem barrier_weight_basic_of : barrier_weight_basic := by
  intro N σ
  unfold IsBarrierWeight
  refine ⟨?_, ?_, ?_⟩
  · -- support: primes below `N`
    intro n hn
    obtain ⟨h1, h2, -⟩ := support_of_ne_zero hn
    exact ⟨h2, h1⟩
  · -- `0 ≤ w n ≤ 3 Λ₁ n`
    intro n
    by_cases hs : n < N ∧ n.Prime ∧ 2 * n ≠ N
    · have hpr : n.Prime := hs.2.1
      rw [primeLog_of_prime hpr]
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      unfold barrierWeight
      rw [if_pos hs]
      split_ifs <;> constructor <;> linarith
    · unfold barrierWeight
      rw [if_neg hs]
      exact ⟨le_refl 0, by linarith [primeLog_nonneg n]⟩
  · -- no Goldbach pair at `N`
    intro a b hab
    by_contra hne
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
    have hNa : N - a = b := by omega
    have hNb : N - b = a := by omega
    obtain ⟨-, hap, h2a⟩ := support_of_ne_zero ha
    obtain ⟨-, hbp, -⟩ := support_of_ne_zero hb
    have pa := paired_of_ne_zero ha (by rw [hNa]; exact hbp)
    have pb := paired_of_ne_zero hb (by rw [hNb]; exact hap)
    rw [hNa] at pa
    rw [hNb, min_comm b a] at pb
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h.le] at pa
      rw [if_neg (not_le.mpr h)] at pb
      omega
    · subst h
      omega
    · rw [if_neg (not_le.mpr h)] at pa
      rw [if_pos h.le] at pb
      omega

end Goldbach
