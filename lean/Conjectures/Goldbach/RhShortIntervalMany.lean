import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge

/-!
# Many Goldbach numbers in every short interval under RH

The verified theorem `Conjectures.Goldbach.RhShortIntervalLarge` states that under the
Riemann hypothesis every interval `(x, x + 123 (log x)^2]` contains a sum of two odd primes.
Iterating it along the recursion `y ↦ y + 123 (log y)^2` shows that the interval
`(x, y_k]` contains at least `k` distinct sums of two primes, where `y_k` is the `k`-th
iterate.  This is the quantitative refinement (many Goldbach numbers in every logarithmic
window) of the verified Chirre–Hagen result.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace RhShortIntervalMany

/-- One step of the recursion `y ↦ y + 123 (log y)^2`. -/
noncomputable def step (y : ℝ) : ℝ := y + 123 * (Real.log y) ^ 2

lemma step_ge (y : ℝ) : y ≤ step y := by
  dsimp [step]
  have : 0 ≤ 123 * (Real.log y) ^ 2 := by positivity
  linarith

lemma iterate_step_ge (x : ℝ) (i : ℕ) : x ≤ (step^[i]) x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step_ge _)

lemma iterate_step_mono (x : ℝ) {r s : ℕ} (hrs : r ≤ s) : (step^[r]) x ≤ (step^[s]) x := by
  induction s with
  | zero => simp [Nat.eq_zero_of_le_zero hrs]
  | succ s ih =>
    rcases Nat.of_le_succ hrs with h | h
    · calc (step^[r]) x ≤ (step^[s]) x := ih h
        _ ≤ step ((step^[s]) x) := step_ge _
        _ = (step^[s + 1]) x := by rw [Function.iterate_succ_apply']
    · rw [h]

/-- Under the Riemann hypothesis, for every `k` and every `x ≥ 1.1 · 10^18` there are at
least `k` distinct sums of two primes in the interval `(x, y_k]`, where `y_k` is the `k`-th
iterate of `y ↦ y + 123 (log y)^2`. -/
theorem rh_short_interval_many (hRH : RiemannHypothesis) (k : ℕ) (x : ℝ)
    (hx : 1100000000000000000 ≤ x) :
    ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ m ∈ S,
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m) ∧ x < (m : ℝ) ∧
        (m : ℝ) ≤ (step^[k]) x := by
  have hex : ∀ i : ℕ, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Odd p ∧ Odd q ∧
      (step^[i]) x < ((p + q : ℕ) : ℝ) ∧ ((p + q : ℕ) : ℝ) ≤ step ((step^[i]) x) := by
    intro i
    have hxi : 1100000000000000000 ≤ (step^[i]) x := hx.trans (iterate_step_ge x i)
    obtain ⟨p, q, hp, hq, hop, hoq, h1, h2⟩ := RhShortIntervalLarge hRH ((step^[i]) x) hxi
    refine ⟨p, q, hp, hq, hop, hoq, h1, ?_⟩
    dsimp [step]
    linarith
  choose pf qf hpf hqf hopf hoqf hlf huf using hex
  let m : ℕ → ℕ := fun i => pf i + qf i
  have hmono : ∀ i j : ℕ, i < j → (m i : ℝ) < (m j : ℝ) := by
    intro i j hij
    have h1 : (m i : ℝ) ≤ step ((step^[i]) x) := huf i
    have h2 : (step^[i + 1]) x ≤ (step^[j]) x := iterate_step_mono x hij
    have h4 : (step^[i]) x < (m i : ℝ) := hlf i
    have h5 : (step^[j]) x < (m j : ℝ) := hlf j
    have h6 : step ((step^[i]) x) = (step^[i + 1]) x := by rw [Function.iterate_succ_apply']
    linarith
  refine ⟨(Finset.range k).image m, ?_, ?_⟩
  · have hinj : Function.Injective m := by
      intro i j hij
      have hij' : (m i : ℝ) = (m j : ℝ) := by exact_mod_cast hij
      rcases lt_trichotomy i j with h | h | h
      · linarith [hmono i j h]
      · exact h
      · linarith [hmono j i h]
    rw [Finset.card_image_of_injective (Finset.range k) hinj, Finset.card_range]
  · intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, hi, rfl⟩
    refine ⟨⟨pf i, qf i, hpf i, hqf i, rfl⟩, ?_, ?_⟩
    · exact (iterate_step_ge x i).trans_lt (hlf i)
    · have h1 : (m i : ℝ) ≤ step ((step^[i]) x) := huf i
      have h2 : step ((step^[i]) x) = (step^[i + 1]) x := by rw [Function.iterate_succ_apply']
      have h4 : i + 1 ≤ k := by have := Finset.mem_range.mp hi; omega
      linarith [iterate_step_mono x h4]

end RhShortIntervalMany
end Conjectures.Goldbach
