import Goldbach.EnergyKRow
import Goldbach.GeneralCoefficient

/-!
# Definitions for the hereditary `k`-fold energy bound

Hereditary `k`-fold additive energy bound: under GRH every set `A` of Goldbach
failures in `[X, 2X]` has `E_k(A) ≥ |A|^(2k) X^(-1/3-ε)`.

Following the formalization notes of §2, the cardinality field of `Targets` is replaced by
nonemptiness, the dyadic support (through `A ⊆ sumFailures X`), and `x^a E_k ≤ m^(2k)`
(`EnergyTargets`). The spectral majorant `|Â|²/(ηm)²` of the weighted Schur test becomes
`|Â|^(2k)/(η'm)^(2k)` with `η' = x^(-ξ/(k+1))` (`specExp`), so that the spectrum costs
`η'^(-2k) ≤ x^(2ξ)`, exactly the loss of the case `k = 1`; the row coefficient is the number of
ordered `2k`-tuples with a given sum difference (`weightedRowMap` on `tuples A k`), whose zero
term is `E_k(A)`.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- The `k`-fold additive energy of `A`: the number of pairs of `k`-tuples of elements of `A`
with equal sums. -/
def energy (k : ℕ) (A : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k => A) ×ˢ Fintype.piFinset (fun _ : Fin k => A)).filter
    (fun q => ∑ i, q.1 i = ∑ i, q.2 i)).card

namespace EnergyK

noncomputable section

/-- The `k`-tuples of elements of `A`. -/
def tuples (A : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => A

/-- The sum of a tuple, as an integer. -/
def tupleSum {k : ℕ} (t : Fin k → ℕ) : ℤ := ∑ i, (t i : ℤ)

/-- The exponents with `s` divided by `k + 1`. Its `η` is the spectral threshold
`x^(-ξ/(k+1))` of the `2k`-th moment. -/
def specExp (p : PSExponents) (k : ℕ) : PSExponents where
  c := p.c
  s := p.s / (k + 1)
  c_pos := p.c_pos
  c_lt := p.c_lt
  s_pos := div_pos p.s_pos (by positivity)
  margin := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have h1 : p.s / ((k : ℝ) + 1) ≤ p.s := div_le_self p.s_pos.le hk
    have h2 := p.margin
    linarith

/-- The spectrum at the threshold `η' m`, `η' = x^(-ξ/(k+1))`. -/
def SpecK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  Spec X A (specExp p k)

/-- The spectral shell: spectrum points whose arc has `B ≥ B₀`. -/
def ℋK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (SpecK X A p k).filter fun j => B₀ X p ≤ B_k X j

/-- The high shell: shell points where the centered sum is at least `2V`. -/
def highShellK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Finset ℕ :=
  (ℋK X A p k).filter fun j => 2 * V X p ≤ ‖F X (α_k X j)‖

/-- The replacement of `Targets`: nonempty Goldbach failures with `x^a E_k ≤ m^(2k)`. -/
def EnergyTargets (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  A ⊆ sumFailures X ∧ A.Nonempty ∧ x X ^ a p * (energy k A : ℝ) ≤ m A ^ (2 * k)

/-- A reference set of the old target size. Admissibility relative to it bounds the short side by
`⌈x^a⌉ x^(-s)`, independently of the targets. -/
def refA (X : ℕ) (p : PSExponents) : Finset ℕ := range ⌈x X ^ a p⌉₊

/-- The spectrum count and the model bound on the shell. -/
def ShellBoundsK (X : ℕ) (A : Finset ℕ) (p : PSExponents) (k : ℕ) : Prop :=
  ((SpecK X A p k).card : ℝ) / P X ≤ x X ^ (2 * ξ p - a p) ∧
  ∀ j ∈ ℋK X A p k, ‖Sg X (α_k X j)‖ ≤ x X ^ (1 - a p + p.s + ξ p)

/-- The `2k`-th moment row of a piece at the grid point `j`. -/
def pieceRowK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (j : ℕ) : ℝ :=
  weightedRowMap (tuples A k) tupleSum T.M T.N (α_k X j)

/-- The height of a good row. -/
def W_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (p : PSExponents) : ℝ :=
  v X p * (T.N : ℝ) * m A ^ (2 * k)

/-- The good rows of a piece inside `E`. -/
def 𝒢_TK (X : ℕ) (A : Finset ℕ) (k : ℕ) (T : Piece) (E : Finset ℕ) (p : PSExponents) :
    Finset ℕ :=
  E.filter fun j => W_TK X A k T p ≤ pieceRowK X A k T j

/-- The tuple triples whose quotient is fine on the prescribed fraction of `Θ`. -/
def commonTriplesK (X : ℕ) (A : Finset ℕ) (k N : ℕ) (Θ : Finset ℕ) (p : PSExponents) :
    Finset (((Fin k → ℕ) × (Fin k → ℕ)) × ℕ) :=
  (tripleSetMap (tuples A k) tupleSum N).filter fun t =>
    ω X p * Θ.card ≤ (witnessCount (P X) Θ (quotMap tupleSum t) (fineWidth X N p) : ℝ)

lemma xi_specExp (p : PSExponents) (k : ℕ) : ξ (specExp p k) = ξ p / (k + 1) := by
  change p.s / ((k : ℝ) + 1) / 10000 = p.s / 10000 / ((k : ℝ) + 1)
  ring

/-- The spectrum loss of the `2k`-th moment is at most that of the second moment at `ξ`. -/
lemma eta_pow_lower {X : ℕ} (hx : 1 ≤ x X) (p : PSExponents) (k : ℕ) :
    x X ^ (-(2 * ξ p)) ≤ η X (specExp p k) ^ (2 * k) := by
  have hx0 : 0 < x X := lt_of_lt_of_le one_pos hx
  unfold η
  rw [← Real.rpow_mul_natCast hx0.le, xi_specExp]
  apply Real.rpow_le_rpow_of_exponent_le hx
  have hξ := PowerSavingShell.xi_pos p
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hk]
  nlinarith

lemma refA_card_lower (X : ℕ) (p : PSExponents) : x X ^ a p ≤ m (refA X p) := by
  unfold m refA
  rw [card_range]
  exact Nat.le_ceil _

lemma refA_card_upper {X : ℕ} (hX : 1 ≤ X) (p : PSExponents) (ha : 0 ≤ a p) :
    m (refA X p) ≤ 2 * x X ^ a p := by
  have hx : 1 ≤ x X := PowerSavingShell.one_le_x hX
  have hone : 1 ≤ x X ^ a p := Real.one_le_rpow hx ha
  unfold m refA
  rw [card_range]
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hx) (a p))
  linarith

end
end EnergyK
end Goldbach
