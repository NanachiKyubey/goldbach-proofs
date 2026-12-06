import Goldbach.Linnik5SieveMassAuxResidual

/-!
# Module 5M, part 3: absolute summability of the residual and its Euler product

`|b(p)|, |b(p²)| ≤ 6/p²`, so `Σ |b| < ∞`. The Euler product of `b` times the product of
`twinFactor` over the primes is `1/2`, hence `Σ b = 1/(2 C₂)`.
-/

namespace Goldbach.Lk5M

open ArithmeticFunction Filter Finset Goldbach.Linnik
open scoped Classical Topology

noncomputable section

lemma hWeight_prime_bounds {p : ℕ} (hp : p.Prime) :
    |hWeight p - 1 / (p : ℝ)| ≤ 6 / (p : ℝ)^2 ∧ |hWeight p / p| ≤ 6 / (p : ℝ)^2 := by
  rw [hWeight_prime hp]
  split_ifs with h2
  · subst h2
    norm_num
  · have hp3 : (3 : ℝ) ≤ p := by
      have h2le := hp.two_le
      have h3 : 3 ≤ p := by omega
      exact_mod_cast h3
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    constructor
    · rw [show 1 / ((p : ℝ) - 2) - 1 / p = 2 / (p * (p - 2)) by
        field_simp [hp2.ne', hp0.ne']
        ring]
      rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [abs_of_nonneg (by positivity), div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

lemma residual_prime_pow_norm_le {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ‖residual (p ^ k)‖ ≤ 6 / (p : ℝ)^2 * (if k ∈ Icc 1 2 then 1 else 0) := by
  obtain ⟨h1, h2⟩ := hWeight_prime_bounds hp
  rw [residual_prime_pow hp, if_neg hk]
  by_cases hk1 : k = 1
  · subst hk1
    rw [if_pos rfl, if_pos (by simp), mul_one, Real.norm_eq_abs]
    exact h1
  · by_cases hk2 : k = 2
    · subst hk2
      rw [if_neg (show (2 : ℕ) ≠ 1 by norm_num), if_pos rfl, if_pos (by simp), mul_one,
        Real.norm_eq_abs, abs_neg]
      exact h2
    · rw [if_neg hk1, if_neg hk2, norm_zero]
      apply mul_nonneg (by positivity)
      split_ifs <;> norm_num

lemma residual_summable_norm : Summable (fun n => ‖residual n‖) := by
  let v : ℕ → ℝ := fun p => 6 / (p : ℝ)^2
  let u : ℕ → ℝ := fun k => if k ∈ Icc 1 2 then 1 else 0
  let b : ℕ × ℕ → ℝ := fun z => v z.1 * u z.2
  have hv : Summable v := by
    simp only [v, div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 6
  have hu : Summable u :=
    summable_of_ne_finset_zero (s := Icc 1 2) fun k hk => if_neg hk
  have hv₀ : 0 ≤ v := fun p => by dsimp [v]; positivity
  have hu₀ : 0 ≤ u := fun k => by dsimp [u]; split_ifs <;> norm_num
  have hb : Summable b := hv.mul_of_nonneg hu hv₀ hu₀
  have hb₀ (z : ℕ × ℕ) : 0 ≤ b z := mul_nonneg (hv₀ z.1) (hu₀ z.2)
  let s (n : ℕ) : Finset (ℕ × ℕ) := n.primeFactors.image (fun p => (p, n.factorization p))
  have hpair (n : ℕ) : Function.Injective (fun p => (p, n.factorization p)) :=
    fun _ _ h => congrArg Prod.fst h
  have hrecover {n : ℕ} (hn : n ≠ 0) : (∏ z ∈ s n, z.1 ^ z.2) = n := by
    rw [show s n = _ from rfl, prod_image (hpair n).injOn]
    exact Nat.prod_factorization_pow_eq_self hn
  have hs : Function.Injective (fun n => s (n + 1)) := by
    intro n m he
    have hnm : n + 1 = m + 1 := (hrecover (Nat.succ_ne_zero n)).symm.trans
      ((congrArg (fun t : Finset (ℕ × ℕ) => ∏ z ∈ t, z.1 ^ z.2) he).trans
        (hrecover (Nat.succ_ne_zero m)))
    exact Nat.add_right_cancel hnm
  apply (summable_nat_add_iff (f := fun n => ‖residual n‖) 1).mp
  refine ((summable_finsetProd_of_summable_nonneg hb₀ hb).comp_injective hs).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  change ‖residual (n + 1)‖ ≤ ∏ z ∈ s (n + 1), b z
  rw [IsMultiplicative.multiplicative_factorization _ residual_multiplicative (Nat.succ_ne_zero n),
    Finsupp.prod, Nat.support_factorization, norm_prod, show s (n + 1) = _ from rfl,
    prod_image (hpair (n + 1)).injOn]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hk : (n + 1).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact residual_prime_pow_norm_le hprime hk

lemma local_mul_twin {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) * (1 + hWeight p) * twinFactor p = if p = 2 then 1 / 2 else 1 := by
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    norm_num [hWeight_prime Nat.prime_two, twinFactor]
  · have hp3 : (3 : ℝ) ≤ p := by
      have h2le := hp.two_le
      have h3 : 3 ≤ p := by omega
      exact_mod_cast h3
    have hlt : 2 < p := by
      have h2le := hp.two_le
      omega
    have h0 : (p : ℝ) ≠ 0 := by positivity
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2' : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [if_neg h2, hWeight_prime hp, if_neg h2, twinFactor, if_pos ⟨hp, hlt⟩]
    field_simp
    ring

/-- `Σ b = 1/(2 C₂)`. -/
lemma residual_tsum : ∑' d, residual d = 1 / (2 * C₂) := by
  have hC : 0 < C₂ := by
    have := lk_twin_of.2.1
    linarith
  have hL := residual_multiplicative.eulerProduct_hasProd residual_summable_norm
  have hT0 : HasProd twinFactor C₂ := lk_twin_of.1.hasProd
  have hinj : Function.Injective (fun p : Nat.Primes => (p : ℕ)) := Subtype.val_injective
  have hT : HasProd (fun p : Nat.Primes => twinFactor (p : ℕ)) C₂ := by
    refine (hinj.hasProd_iff (f := twinFactor) fun x hx => ?_).2 hT0
    have hnp : ¬ x.Prime := fun hxp => hx ⟨⟨x, hxp⟩, rfl⟩
    rw [twinFactor, if_neg (fun h => hnp h.1)]
  have hLT := hL.mul hT
  have hP := hasProd_single
    (f := fun p : Nat.Primes => (∑' e, residual ((p : ℕ) ^ e)) * twinFactor (p : ℕ))
    (⟨2, Nat.prime_two⟩ : Nat.Primes) (fun q hq => by
      have hq2 : (q : ℕ) ≠ 2 := fun h => hq (Subtype.ext h)
      change (∑' e, residual ((q : ℕ) ^ e)) * twinFactor (q : ℕ) = 1
      rw [residual_local_sum q.property, local_mul_twin q.property, if_neg hq2])
  have h2val : (∑' e, residual ((2 : ℕ) ^ e)) * twinFactor 2 = 1 / 2 := by
    rw [residual_local_sum Nat.prime_two, local_mul_twin Nat.prime_two, if_pos rfl]
  have key : (∑' n, residual n) * C₂ = 1 / 2 := (hLT.unique hP).trans h2val
  rw [eq_div_iff (by positivity)]
  linear_combination 2 * key

end
end Goldbach.Lk5M
