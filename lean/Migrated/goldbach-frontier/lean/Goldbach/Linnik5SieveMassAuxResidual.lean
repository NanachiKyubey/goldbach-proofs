import Goldbach.Linnik5SieveMassAuxSplit
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Module 5M, part 2: the multiplicative residual of `hWeight`

`hWeight = b * (1/n)` (Dirichlet convolution) with the multiplicative residual
`b = hWeight * (μ(n)/n)`. On prime powers `b(p) = h(p) - 1/p`, `b(p²) = -h(p)/p` and
`b(p^k) = 0` for `k ≥ 3`, so `Σ |b| < ∞`, the local factor is `(1 - 1/p)(1 + h(p))`, and
`Σ b = 1/(2 C₂)` because the local factor times `twinFactor p` is `1/2` at `p = 2` and `1` at
every odd prime.
-/

namespace Goldbach.Lk5M

open ArithmeticFunction Filter Finset Goldbach.Linnik
open scoped Classical Topology

noncomputable section

/-- `hWeight` as an arithmetic function. -/
def hTerm : ArithmeticFunction ℝ := ⟨hWeight, hWeight_zero⟩

lemma hTerm_apply (n : ℕ) : hTerm n = hWeight n := rfl

lemma hTerm_multiplicative : hTerm.IsMultiplicative := by
  refine ⟨by simp [hTerm_apply], fun {m n} hmn => ?_⟩
  simp only [hTerm_apply]
  exact hWeight_mul hmn

def harmonicTerm : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

def mobiusHarmonicTerm : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ).pmul harmonicTerm

lemma mobiusHarmonicTerm_apply (n : ℕ) :
    mobiusHarmonicTerm n = ((moebius n : ℤ) : ℝ) * (n : ℝ)⁻¹ := rfl

/-- The residual `b = h * (μ/n)`. -/
def residual : ArithmeticFunction ℝ := hTerm * mobiusHarmonicTerm

lemma harmonicTerm_multiplicative : harmonicTerm.IsMultiplicative := by
  refine ⟨by simp [harmonicTerm], fun {m n} _ => ?_⟩
  change ((m*n : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
  rw [Nat.cast_mul, mul_inv]

lemma residual_multiplicative : residual.IsMultiplicative :=
  hTerm_multiplicative.mul (isMultiplicative_moebius.intCast.pmul harmonicTerm_multiplicative)

lemma mobiusHarmonicTerm_mul : mobiusHarmonicTerm * harmonicTerm = 1 := by
  ext n
  have h := congrArg (fun a : ArithmeticFunction ℝ => a n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  rw [ArithmeticFunction.mul_apply] at h
  calc
    (mobiusHarmonicTerm * harmonicTerm) n =
        ∑ x ∈ n.divisorsAntidiagonal, (n : ℝ)⁻¹ *
          ((moebius : ArithmeticFunction ℝ) x.1 * (zeta : ArithmeticFunction ℝ) x.2) := by
      rw [ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx₂ : x.2 ≠ 0 := by
        rintro hx₂
        simp [hx₂] at hprod
        exact hn hprod.symm
      have hcast : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast hprod
      simp only [mobiusHarmonicTerm_apply, harmonicTerm, coe_mk, natCoe_apply,
        intCoe_apply, zeta_apply_ne hx₂, Nat.cast_one, mul_one]
      rw [← hcast, mul_inv]
      ring
    _ = (n : ℝ)⁻¹ * (1 : ArithmeticFunction ℝ) n := by rw [← mul_sum, h]
    _ = (1 : ArithmeticFunction ℝ) n := by by_cases hn : n = 1 <;> simp [one_apply, hn]

lemma residual_mul_harmonic : residual * harmonicTerm = hTerm := by
  rw [residual, mul_assoc, mobiusHarmonicTerm_mul, mul_one]

/-! ### Values on primes and prime powers -/

lemma hWeight_pow_of_two_le {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : hWeight (p ^ k) = 0 := by
  apply hWeight_of_not
  rintro ⟨-, hsq⟩
  have h := (Nat.squarefree_pow_iff hp.ne_one (by omega)).1 hsq
  exact absurd h.2 (by omega)

lemma hWeight_prime {p : ℕ} (hp : p.Prime) :
    hWeight p = if p = 2 then 0 else 1 / ((p : ℝ) - 2) := by
  split_ifs with h2
  · subst h2
    apply hWeight_of_not
    rintro ⟨hodd, -⟩
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
  · unfold hWeight
    rw [if_pos ⟨hp.odd_of_ne_two h2, hp.squarefree⟩, hp.primeFactors, prod_singleton]

lemma residual_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    residual (p ^ k) = if k = 0 then 1 else if k = 1 then hWeight p - 1 / (p : ℝ)
      else if k = 2 then -(hWeight p / p) else 0 := by
  have hμ (i : ℕ) (hi : 2 ≤ i) : moebius (p ^ i) = 0 := by
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  have hterm : ∀ i ∈ range (k + 1),
      hTerm (p ^ i) * mobiusHarmonicTerm (p ^ k / p ^ i) =
        hTerm (p ^ i) * mobiusHarmonicTerm (p ^ (k-i)) := by
    intro i hi
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.pow_div hi' hp.pos]
  rw [residual, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => hTerm a * mobiusHarmonicTerm b),
    Nat.sum_divisors_prime_pow hp, sum_congr rfl hterm]
  rcases k with _ | _ | _ | k
  · simp [hTerm_apply, mobiusHarmonicTerm_apply]
  · simp [Finset.sum_range_succ, hTerm_apply, mobiusHarmonicTerm_apply, moebius_apply_prime hp]
    ring
  · simp [Finset.sum_range_succ, hTerm_apply, mobiusHarmonicTerm_apply, hμ 2 le_rfl,
      moebius_apply_prime hp, hWeight_pow_of_two_le hp le_rfl]
    ring
  · simp only [Nat.succ_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    apply sum_eq_zero
    intro i hi
    have hi' : i ≤ k + 3 := by simpa [Nat.lt_succ_iff] using hi
    by_cases h : 2 ≤ i
    · simp [hTerm_apply, hWeight_pow_of_two_le hp h]
    · have hk : 2 ≤ k + 3 - i := by omega
      simp [mobiusHarmonicTerm_apply, hμ _ hk]

lemma residual_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : k ∉ range 3) :
    residual (p ^ k) = 0 := by
  have hk' : 3 ≤ k := not_lt.mp (fun h => hk (mem_range.mpr h))
  rw [residual_prime_pow hp, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma residual_local_sum {p : ℕ} (hp : p.Prime) :
    ∑' k : ℕ, residual (p ^ k) = (1 - 1 / (p : ℝ)) * (1 + hWeight p) := by
  rw [tsum_eq_sum (s := range 3) (fun _ hk => residual_pow_eq_zero hp hk)]
  simp [sum_range_succ, residual_prime_pow hp]
  ring

end
end Goldbach.Lk5M
