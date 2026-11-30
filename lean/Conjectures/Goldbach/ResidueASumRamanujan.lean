import Mathlib
import Conjectures.Goldbach.MajorArcResidueSplit
import Conjectures.Goldbach.RamanujanSumBasics

/-!
# The a-sum of the major arc model as a double Ramanujan sum

At the major arc point `a / q + β` the exponential sum splits into residue classes
(`Conjectures.Goldbach.MajorArcResidueSplit`), the class `r` carrying the phase
`E (r * a / q)`. Squaring and summing over the reduced residue numerators `a` modulo `q`
turns those phases into Ramanujan sums: this module proves that step.

* `pairTerm`, `aSum`: the model term `E (r a / q) E (s a / q) Sres r Sres s E (-n β)` and its
  sum over the reduced residue numerators `a`.
* `pairTerm_phase`: the two phases combine into `E ((r + s) a / q)`.
* `sum_phase_eq_cR`, `aSum_eq_ramanujan`: summing over `a` gives `cR q (r + s)`, so `aSum`
  is the double sum `∑ r, ∑ s, cR q (r + s) Sres r Sres s E (-n β)`.
* `aSum_diag`: the split of that double sum into the diagonal `r = s`, where the arithmetic
  factor is `cR q (2 r)`, and the off-diagonal `r ≠ s`.
* `sum_S_sq_phase_eq_aSum`: `aSum` is the sum over reduced residues of the squared
  exponential sum times `E (-n β)`.
* `norm_aSum_le_of`, `norm_aSum_le_totient`, `norm_aSum_le_sum_cR`, `norm_diag_le`: bounds
  for the model sum and for its diagonal part.
* `aSum_one`: at the modulus `q = 1` the model is `S n u β * S n u β * E (-n β)`.

Caveat. The community sum `cR q k` runs over `Finset.Icc 0 q`, which at `q = 1` has two
elements, both coprime to `1`, so `cR 1 k = 2`; the sum in `aSum` runs over `Finset.range q`.
The identification with `cR` therefore carries the hypothesis `2 ≤ q`, and the modulus
`q = 1` is covered separately by `aSum_one`.

The two community characters `E` of the two modules are definitionally equal, so the phases
of `MajorArcResidueSplit` can be summed into the Ramanujan sums of `RamanujanSumBasics`.
-/

open Conjectures.Goldbach.MajorArcResidueSplit_aux
open Conjectures.Goldbach.RamanujanSumBasics_aux
  (cR filter_coprime_Icc_eq_range cR_periodic norm_cR_le)

namespace Conjectures.Goldbach.ResidueASumRamanujan_aux

/-- The model term of the squared exponential sum at the major arc point `a / q + β`,
with the residue classes `r` and `s` separated. -/
noncomputable def pairTerm (n q a r s : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  E ((r : ℝ) * (a : ℝ) / (q : ℝ)) * E ((s : ℝ) * (a : ℝ) / (q : ℝ)) *
    (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))

/-- The sum of `pairTerm` over the reduced residue numerators `a` modulo `q` and over the
residue classes `r`, `s`. -/
noncomputable def aSum (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) : ℂ :=
  Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
    (fun a => Finset.sum (Finset.range q)
      (fun r => Finset.sum (Finset.range q) (fun s => pairTerm n q a r s u β)))

/-- The two class phases of a term combine into the phase of the sum of the classes. -/
theorem pairTerm_phase (n q a r s : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    pairTerm n q a r s u β =
      E (((r + s : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) *
        (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)) := by
  unfold pairTerm
  have harg : (r : ℝ) * (a : ℝ) / (q : ℝ) + (s : ℝ) * (a : ℝ) / (q : ℝ) =
      ((r + s : ℕ) : ℝ) * (a : ℝ) / (q : ℝ) := by
    push_cast
    ring
  rw [← harg, E_add]

/-- The phase sum over the reduced residue numerators is the Ramanujan sum. -/
theorem sum_phase_eq_cR (q k : ℕ) (hq : 2 ≤ q) :
    Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
        (fun a => E ((k : ℝ) * (a : ℝ) / (q : ℝ))) = cR q k := by
  unfold cR
  rw [filter_coprime_Icc_eq_range q hq]
  refine Finset.sum_congr rfl ?_
  intro a _
  have harg : (k : ℝ) * (a : ℝ) / (q : ℝ) = (a : ℝ) * (k : ℝ) / (q : ℝ) := by ring
  calc E ((k : ℝ) * (a : ℝ) / (q : ℝ))
      = E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := by rw [harg]
    _ = Conjectures.Goldbach.RamanujanSumBasics_aux.E ((a : ℝ) * (k : ℝ) / (q : ℝ)) := rfl

/-- The a-sum of the major arc model as a double sum of Ramanujan sums. -/
theorem aSum_eq_ramanujan (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    aSum n q u β =
      Finset.sum (Finset.range q) (fun r => Finset.sum (Finset.range q) (fun s =>
        cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))) := by
  unfold aSum
  simp_rw [pairTerm_phase]
  rw [Finset.sum_comm (s := (Finset.range q).filter (fun a => Nat.Coprime a q))
    (t := Finset.range q)]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [Finset.sum_comm (s := (Finset.range q).filter (fun a => Nat.Coprime a q))
    (t := Finset.range q)]
  refine Finset.sum_congr rfl ?_
  intro s _
  rw [← Finset.sum_mul, sum_phase_eq_cR q (r + s) hq]

/-- The a-sum split into its diagonal part `r = s`, where the arithmetic factor is the
Ramanujan sum at `2 * r`, and its off-diagonal part `r ≠ s`. -/
theorem aSum_diag (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    aSum n q u β =
      (Finset.sum (Finset.range q) (fun r =>
        cR q (2 * r) * (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)))) +
      (Finset.sum (Finset.range q) (fun r =>
        Finset.sum ((Finset.range q).filter (fun s => s ≠ r)) (fun s =>
          cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))) := by
  rw [aSum_eq_ramanujan n q u β hq]
  have hsplit : ∀ r : ℕ,
      Finset.sum (Finset.range q)
          (fun s => cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) =
        Finset.sum ((Finset.range q).filter (fun s => s = r))
          (fun s => cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) +
        Finset.sum ((Finset.range q).filter (fun s => s ≠ r))
          (fun s => cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) := by
    intro r
    have hsplit' := Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun s => s = r)
      (fun s => cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))
    have hfilt : (Finset.range q).filter (fun s => ¬ s = r) =
        (Finset.range q).filter (fun s => s ≠ r) :=
      Finset.filter_congr (fun s _ => Iff.of_eq (ne_eq s r).symm)
    rw [hfilt] at hsplit'
    exact hsplit'.symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, add_left_inj]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hdiag : Finset.sum ((Finset.range q).filter (fun s => s = r))
        (fun s => cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) =
      cR q (r + r) * (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)) := by
    refine Finset.sum_eq_single_of_mem r (Finset.mem_filter.mpr ⟨hr, rfl⟩) ?_
    intro b hb hne
    exact absurd (Finset.mem_filter.mp hb).2 hne
  rw [hdiag]
  have h2 : r + r = 2 * r := by omega
  rw [h2]

/-- The a-sum is the sum over the reduced residue numerators of the squared exponential
sum at `a / q + β` times the phase `E (-n β)`. -/
theorem sum_S_sq_phase_eq_aSum (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 1 ≤ q) :
    Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
        (fun a => S n u ((a : ℝ) / (q : ℝ) + β) * S n u ((a : ℝ) / (q : ℝ) + β) *
          E (-(n : ℝ) * β)) = aSum n q u β := by
  unfold aSum
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [S_shift n u q a β hq, Finset.sum_mul_sum (Finset.range q) (Finset.range q)]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro r _
  refine Finset.sum_congr rfl ?_
  intro s _
  unfold pairTerm
  ring

/-- The a-sum is bounded by any uniform bound `C` on the modulus of the Ramanujan sums
times the square of the ℓ¹ mass of the class sums. -/
theorem norm_aSum_le_of (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) {C : ℝ}
    (hC : ∀ k : ℕ, ‖cR q k‖ ≤ C) :
    ‖aSum n q u β‖ ≤ C * (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by
  rw [aSum_eq_ramanujan n q u β hq]
  have h1 : ‖Finset.sum (Finset.range q) (fun r => Finset.sum (Finset.range q) (fun s =>
        cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))‖ ≤
      Finset.sum (Finset.range q) (fun r => Finset.sum (Finset.range q) (fun s =>
        C * (‖Sres n q r u β‖ * ‖Sres n q s u β‖))) := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro r _
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro s _
    have hnorm : ‖cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))‖ =
        ‖cR q (r + s)‖ * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) := by
      simp only [norm_mul, norm_E]
      ring
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (hC (r + s))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h2 : Finset.sum (Finset.range q) (fun r => Finset.sum (Finset.range q) (fun s =>
        C * (‖Sres n q r u β‖ * ‖Sres n q s u β‖))) =
      C * (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by
    have e1 : ∀ r : ℕ, Finset.sum (Finset.range q) (fun s =>
        C * (‖Sres n q r u β‖ * ‖Sres n q s u β‖)) =
        C * ‖Sres n q r u β‖ * Finset.sum (Finset.range q) (fun s => ‖Sres n q s u β‖) := by
      intro r
      have e2 : ∀ s : ℕ, C * (‖Sres n q r u β‖ * ‖Sres n q s u β‖) =
          (C * ‖Sres n q r u β‖) * ‖Sres n q s u β‖ := fun s => by ring
      simp_rw [e2, ← Finset.mul_sum]
    simp_rw [e1, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  exact h1.trans_eq h2

/-- The a-sum is bounded by `φ q` times the square of the ℓ¹ mass of the class sums. -/
theorem norm_aSum_le_totient (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖aSum n q u β‖ ≤
      (Nat.totient q : ℝ) * (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 :=
  norm_aSum_le_of n q u β hq (fun k => norm_cR_le (by omega))

/-- The a-sum is bounded by the ℓ¹ mass of the Ramanujan sums over a full residue system
times the square of the ℓ¹ mass of the class sums. -/
theorem norm_aSum_le_sum_cR (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖aSum n q u β‖ ≤
      (Finset.sum (Finset.range q) (fun r => ‖cR q r‖)) *
        (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2 := by
  refine norm_aSum_le_of n q u β hq (fun k => ?_)
  have hk : ‖cR q k‖ = ‖cR q (Nat.mod k q)‖ := by
    rw [cR_periodic (by omega : 1 ≤ q)]
  rw [hk]
  exact Finset.single_le_sum (fun i _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt k (by omega)))

/-- The diagonal part of the a-sum is bounded by `φ q` times the ℓ² mass of the class
sums. -/
theorem norm_diag_le (n q : ℕ) (u : ℕ → ℝ) (β : ℝ) (hq : 2 ≤ q) :
    ‖Finset.sum (Finset.range q) (fun r =>
        cR q (2 * r) * (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)))‖ ≤
      (Nat.totient q : ℝ) * Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro r _
  have hnorm : ‖cR q (2 * r) * (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β))‖ =
      ‖cR q (2 * r)‖ * ‖Sres n q r u β‖ ^ 2 := by
    simp only [norm_mul, norm_E]
    ring
  rw [hnorm]
  exact mul_le_mul_of_nonneg_right (norm_cR_le (by omega)) (sq_nonneg _)

/-- At the modulus `q = 1` the only reduced residue numerator is `a = 0` and the a-sum is
the squared exponential sum times the phase `E (-n β)`. -/
theorem aSum_one (n : ℕ) (u : ℕ → ℝ) (β : ℝ) :
    aSum n 1 u β = S n u β * S n u β * E (-(n : ℝ) * β) := by
  have hSres : Sres n 1 0 u β = S n u β := by
    have h := Sres_sum n 1 u β (by omega)
    simpa using h
  unfold aSum
  have hset : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, -⟩
      omega
    · rintro rfl
      exact ⟨by omega, Nat.coprime_one_right 0⟩
  rw [hset, Finset.sum_singleton]
  have hpair : pairTerm n 1 0 0 0 u β = S n u β * S n u β * E (-(n : ℝ) * β) := by
    unfold pairTerm
    have hz : ((0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by simp
    simp only [hz, E_zero, hSres]
    ring
  simpa using hpair

end Conjectures.Goldbach.ResidueASumRamanujan_aux

namespace Conjectures.Goldbach

open Conjectures.Goldbach.ResidueASumRamanujan_aux

/-- Bundle of the a-sum facts: the phases of the residue classes combine, the sum over the
reduced residue numerators is a double sum of Ramanujan sums, that double sum splits into
its diagonal and off-diagonal parts, and the whole sum is bounded by `φ q` times the square
of the ℓ¹ mass of the class sums. -/
theorem ResidueASumRamanujan :
    (∀ (n q a r s : ℕ) (u : ℕ → ℝ) (β : ℝ),
      pairTerm n q a r s u β =
        E (((r + s : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) *
          (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))) ∧
    (∀ (n q : ℕ) (u : ℕ → ℝ) (β : ℝ), 2 ≤ q →
      aSum n q u β =
        Finset.sum (Finset.range q) (fun r => Finset.sum (Finset.range q) (fun s =>
          cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β))))) ∧
    (∀ (n q : ℕ) (u : ℕ → ℝ) (β : ℝ), 2 ≤ q →
      aSum n q u β =
        (Finset.sum (Finset.range q) (fun r =>
          cR q (2 * r) * (Sres n q r u β * Sres n q r u β * E (-(n : ℝ) * β)))) +
        (Finset.sum (Finset.range q) (fun r =>
          Finset.sum ((Finset.range q).filter (fun s => s ≠ r)) (fun s =>
            cR q (r + s) * (Sres n q r u β * Sres n q s u β * E (-(n : ℝ) * β)))))) ∧
    (∀ (n q : ℕ) (u : ℕ → ℝ) (β : ℝ), 2 ≤ q →
      ‖aSum n q u β‖ ≤ (Nat.totient q : ℝ) *
        (Finset.sum (Finset.range q) (fun r => ‖Sres n q r u β‖)) ^ 2) ∧
    (∀ (n q : ℕ) (u : ℕ → ℝ) (β : ℝ), 1 ≤ q →
      Finset.sum ((Finset.range q).filter (fun a => Nat.Coprime a q))
          (fun a => S n u ((a : ℝ) / (q : ℝ) + β) * S n u ((a : ℝ) / (q : ℝ) + β) *
            E (-(n : ℝ) * β)) = aSum n q u β) := by
  refine ⟨pairTerm_phase, aSum_eq_ramanujan, aSum_diag, norm_aSum_le_totient,
    sum_S_sq_phase_eq_aSum⟩

end Conjectures.Goldbach
