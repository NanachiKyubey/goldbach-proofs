import Goldbach.DoubleSieve6PiecesBare
import Goldbach.DoubleSieve6PiecesFactorizations

/-! Expand the exact frozen bare coefficient as five positive factors. -/

namespace Goldbach.DS6.Pieces

open Finset DS5Pieces
open scoped Classical

noncomputable section

def barePrefix (X : ℕ) (p : RangeParams) (d : ℕ) : Prop :=
  smallPrimes (sr2Z (Y X) p.t) d ∧ (d : ℝ) < x X ^ p.r

def barePrefixes (X : ℕ) (p : RangeParams) : Finset ℕ :=
  (Icc 1 (Y X)).filter (barePrefix X p)

def bareCoefficient (D : Table) (X e₁ e₂ : ℕ) : ℝ :=
  (Real.log (x X) / D.scale) * srMu e₁ * srMu e₂

private def beforePrefixExpansion (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (ref : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) (q u v : ℕ) : ℂ :=
  let n := q * u * v
  let z := sr2Z (Y X) p.t
  let U := unstopped z (x X ^ p.r)
  if outputTest (I X) n ∧ q.Prime ∧ z ≤ q then
    ((((Real.log (x X) / D.scale) * pairedColumn g D (ref X n) q u v * (U u * U v)) : ℝ) : ℂ) *
      e ((n : ℝ) * α)
  else 0

def bareAtom (g : Grid) (D : Table) (p : RangeParams) (I : ℕ → ℝ × ℝ)
    (ref : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) (q e₁ e₂ u v : ℕ) : ℂ :=
  let n := q * (e₁ * u) * (e₂ * v)
  let z := sr2Z (Y X) p.t
  if outputTest (I X) n ∧ q.Prime ∧ z ≤ q ∧ barePrefix X p e₁ ∧ barePrefix X p e₂ then
    ((bareCoefficient D X e₁ e₂ * pairedColumn g D (ref X n) q (e₁ * u) (e₂ * v) : ℝ) : ℂ) *
      e ((n : ℝ) * α)
  else 0

private theorem beforePrefixExpansion_eq (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) :
    dsWhat (pairedUnstoppedAt g D p I ref) X α =
      ∑ n ∈ Icc 1 (Y X), ∑ q ∈ n.divisors, ∑ u ∈ (n / q).divisors,
        beforePrefixExpansion g D p I ref X α q u (n / q / u) := by
  unfold dsWhat dsWC expSum
  refine sum_congr rfl fun n _ => ?_
  have hprod {q u : ℕ} (hq : q ∈ n.divisors) (hu : u ∈ (n / q).divisors) :
      q * u * (n / q / u) = n := by
    rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hu),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)]
  by_cases hout : outputTest (I X) n
  · simp only [pairedUnstoppedAt, if_pos hout, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul]
    rw [primeFactors_eq_filter_divisors, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hp : q.Prime
    · rw [if_pos hp]
      refine sum_congr rfl fun u hu => ?_
      rw [rough_indicator_prime _ hp]
      by_cases hz : sr2Z (Y X) p.t ≤ q <;>
        simp only [beforePrefixExpansion, hprod hq hu, hout, hp, hz, and_self, and_false,
          if_true, if_false, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_zero,
          mul_one, mul_zero, zero_mul, mul_assoc]
    · rw [if_neg hp]
      exact (sum_eq_zero fun u hu => by simp only [beforePrefixExpansion, hprod hq hu,
        hp, false_and, and_false, if_false]).symm
  · simp only [pairedUnstoppedAt, if_neg hout, Complex.ofReal_zero, zero_mul]
    symm
    exact sum_eq_zero fun q hq => sum_eq_zero fun u hu => by
      simp only [beforePrefixExpansion, hprod hq hu, hout, false_and, if_false]

private theorem split_prefix_summands (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) (q u v : ℕ) :
    beforePrefixExpansion g D p I ref X α q u v =
      ∑ e₁ ∈ u.divisors, ∑ e₂ ∈ v.divisors, bareAtom g D p I ref X α q e₁ e₂ (u / e₁) (v / e₂) := by
  let z := sr2Z (Y X) p.t
  let n := q * u * v
  have he (a : ℕ) : unstopped z (x X ^ p.r) a =
      ∑ b ∈ a.divisors, if barePrefix X p b then srMu b else 0 := by
    rw [unstopped, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : barePrefix X p b
    · rw [if_pos h, if_pos (show smallPrimes z b ∧ (b : ℝ) < x X ^ p.r from h)]
    · rw [if_neg h, if_neg (show ¬(smallPrimes z b ∧ (b : ℝ) < x X ^ p.r) from h)]
  have hprod {e₁ e₂ : ℕ} (h₁ : e₁ ∈ u.divisors) (h₂ : e₂ ∈ v.divisors) :
      e₁ * (u / e₁) = u ∧ e₂ * (v / e₂) = v :=
    ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h₁), Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h₂)⟩
  by_cases h : outputTest (I X) n ∧ q.Prime ∧ z ≤ q
  · have h' : outputTest (I X) (q * u * v : ℕ) ∧ q.Prime ∧ sr2Z (Y X) p.t ≤ q := h
    simp only [beforePrefixExpansion, if_pos h']
    simp only [← show z = sr2Z (Y X) p.t from rfl, he,
      mul_sum, sum_mul, Complex.ofReal_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e₁ h₁ => sum_congr rfl fun e₂ h₂ => ?_
    obtain ⟨hu, hv⟩ := hprod h₁ h₂
    by_cases h₃ : barePrefix X p e₁ <;> by_cases h₄ : barePrefix X p e₂ <;>
      simp only [bareAtom, hu, hv, h'.1, h'.2.1, h'.2.2, h₃, h₄, and_true, and_false,
        if_true, if_false, zero_mul, mul_zero, Complex.ofReal_zero, bareCoefficient,
        Complex.ofReal_mul]
    ring
  · have h' : ¬(outputTest (I X) (q * u * v : ℕ) ∧ q.Prime ∧ sr2Z (Y X) p.t ≤ q) := h
    simp only [beforePrefixExpansion, if_neg h']
    symm
    refine sum_eq_zero fun e₁ h₁ => sum_eq_zero fun e₂ h₂ => ?_
    obtain ⟨hu, hv⟩ := hprod h₁ h₂
    dsimp only [bareAtom]
    rw [hu, hv, if_neg (fun he => h' ⟨he.1, he.2.1, he.2.2.1⟩)]

theorem pairedUnstoppedAt_factorization (g : Grid) (D : Table) (p : RangeParams)
    (I : ℕ → ℝ × ℝ) (ref : ℕ → ℕ → ℝ) (X : ℕ) (α : ℝ) :
    dsWhat (pairedUnstoppedAt g D p I ref) X α =
      ∑ q ∈ Icc 1 (Y X), ∑ e₁ ∈ Icc 1 (Y X), ∑ u ∈ Icc 1 (Y X),
        ∑ e₂ ∈ Icc 1 (Y X), ∑ v ∈ Icc 1 (Y X),
          if q * (e₁ * u) * (e₂ * v) ≤ Y X then bareAtom g D p I ref X α q e₁ e₂ u v else 0 := by
  rw [beforePrefixExpansion_eq, sum_factor_triples]
  refine sum_congr rfl fun q hq => ?_
  simp only [split_prefix_summands]
  exact sum_split_sides (Y X) q (mem_Icc.mp hq).1 (bareAtom g D p I ref X α q)

end

end Goldbach.DS6.Pieces
