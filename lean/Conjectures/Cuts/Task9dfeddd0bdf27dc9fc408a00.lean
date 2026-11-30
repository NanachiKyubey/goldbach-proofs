import Mathlib

/-!
# L-goldbach-cut-9dfeddd0bdf27dc9fc408a00

The explicit weight on the modulus band `(X^(1/2), X^(3/5)]` sums to at most `C X / log^e X`.

The summand is `X / (φ(q) log^(e+2) X)` when `q` has a prime factor `p` with `p^10 > X^3`,
and `0` otherwise; dropping the indicator, the whole sum is at most
`(X / log^(e+2) X) · ∑_{q ≤ X^(3/5)} 1/φ(q)`.

The only estimate needed is the harmonic bound for the reciprocal totient
`∑_{q ≤ N} 1/φ(q) ≤ e^2 (1 + log N)`, proved here by the Euler product
`φ(q) = q ∏_{p ∣ q} (1 - 1/p)`, the pointwise bound `(1 - 1/p)⁻¹ ≤ 1 + 2/p`, the expansion of
that product over the subsets of the prime factors, and the harmonic bound
`∑_{m ≤ N} 1/m ≤ 1 + log N` on the multiples of each squarefree product.

Adapted from the accepted `Conjectures.Goldbach.PacketTotientHarmonicBudget`
(Euler product for the totient, `Finset.prod_primes_dvd`, the multiples/harmonic step and
the `exp`-product bound), with the weight `1/φ` in place of `q/φ(q)^2`.
-/

namespace Conjectures.Cuts.Task9dfeddd0bdf27dc9fc408a00_aux

private lemma t9_harm (X : ℕ) :
    (∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ))) ≤ 1 + Real.log (X : ℝ) := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa using h

private lemma t9_factor (p : ℕ) (hp : 2 ≤ p) :
    ((1 - (p : ℝ)⁻¹)⁻¹) ≤ 1 + 2 / (p : ℝ) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have e : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div, div_le_iff₀ (by linarith)]
  have : (1 + 2 / (p : ℝ)) = ((p : ℝ) + 2) / p := by field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hp0]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p - 2) (by linarith : (0 : ℝ) ≤ p + 1)]

private lemma t9_inv_totient (q : ℕ) (hq : 0 < q) :
    (1 : ℝ) / ((q.totient : ℝ)) ≤ (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 2 / (p : ℝ)) := by
  have ht : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors q
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) this
    push_cast at h2
    exact h2
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hP : (0 : ℝ) < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hpos
  have e : (1 : ℝ) / ((q.totient : ℝ))
      = (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹) := by
    rw [ht]
    simp only [one_div, mul_inv, Finset.prod_inv_distrib]
  rw [e]
  have hq1 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun p hp => by have := hpos p hp; positivity)
    (fun p hp => t9_factor p (Nat.prime_of_mem_primeFactors hp).two_le)) hq1

private lemma t9_mult (X D : ℕ) (hD : 0 < D) (w : ℝ) (hw : 0 ≤ w) :
    (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ w / D * (1 + Real.log (X : ℝ)) := by
  have hsub : (Finset.Icc 1 X).filter (fun q => D ∣ q) ⊆ (Finset.Icc 1 X).image (fun m => D * m) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hq
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨m, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · nlinarith
  calc (∑ q ∈ (Finset.Icc 1 X).filter (fun q => D ∣ q), w * (1 / (q : ℝ)))
      ≤ ∑ q ∈ (Finset.Icc 1 X).image (fun m => D * m), w * (1 / (q : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro i _ _; positivity
    _ = ∑ m ∈ Finset.Icc 1 X, w * (1 / ((D * m : ℕ) : ℝ)) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hD h
    _ = w / D * ∑ m ∈ Finset.Icc 1 X, (1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        push_cast
        field_simp
    _ ≤ w / D * (1 + Real.log (X : ℝ)) := by
        apply mul_le_mul_of_nonneg_left (t9_harm X)
        have : (0 : ℝ) < D := by exact_mod_cast hD
        positivity

private lemma t9_primes_sq (X : ℕ) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (2 / ((p : ℝ)) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 1 (X + 1)
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆ Finset.Ioo 1 (X + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_Ioo]
    have := hp.2.two_le
    omega
  calc ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (2 / ((p : ℝ)) ^ 2)
      = 2 * ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (((p : ℝ)) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; rw [div_eq_mul_inv]
    _ ≤ 2 * ∑ p ∈ Finset.Ioo 1 (X + 1), (((p : ℝ)) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intros; positivity
    _ ≤ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        norm_num at h
        linarith
    _ = 2 := by ring

/-- The harmonic bound for the reciprocal totient. -/
theorem t9_totient_harm (X : ℕ) :
    (∑ q ∈ Finset.Icc 1 X, (1 : ℝ) / ((q.totient : ℝ)))
      ≤ Real.exp 2 * (1 + Real.log (X : ℝ)) := by
  classical
  set P : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime with hPdef
  set w : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (2 / (p : ℝ)) with hw
  have hPf : ∀ q ∈ Finset.Icc 1 X, q.primeFactors ⊆ P := by
    intro q hq p hp
    have hq' := Finset.mem_Icc.mp hq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    simp only [hPdef, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpp.one_le, le_trans (Nat.le_of_dvd (by omega) hd) hq'.2⟩, hpp⟩
  have step1 : ∀ q ∈ Finset.Icc 1 X, (1 : ℝ) / ((q.totient : ℝ))
      ≤ ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) := by
    intro q hq
    have hq' := Finset.mem_Icc.mp hq
    refine (t9_inv_totient q (by omega)).trans ?_
    rw [Finset.prod_one_add]
    rw [← Finset.mul_sum]
    apply le_of_eq
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.trans (hPf q hq), h⟩
      · intro h; exact h.2
    · intros; rfl
  have step2 : ∀ s ∈ P.powerset,
      (∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0))
        ≤ (∏ p ∈ s, (2 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
    intro s hs
    have hsP : ∀ p ∈ s, p.Prime := by
      intro p hp
      have := Finset.mem_powerset.mp hs hp
      simp only [hPdef, Finset.mem_filter] at this
      exact this.2
    have hD : 0 < ∏ p ∈ s, p := Finset.prod_pos (fun p hp => (hsP p hp).pos)
    have hw0 : 0 ≤ w s := Finset.prod_nonneg (fun p _ => by positivity)
    have hval : w s / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (2 / ((p : ℝ)) ^ 2) := by
      rw [hw]; simp only
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (0 : ℝ) < p := by exact_mod_cast (hsP p hp).pos
      field_simp
    rw [← hval]
    refine le_trans ?_ (t9_mult X _ hD (w s) hw0)
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun q => ∏ p ∈ s, p ∣ q)]
    have h0 : (∑ q ∈ (Finset.Icc 1 X).filter (fun q => ¬ ∏ p ∈ s, p ∣ q),
        (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq1 := (Finset.mem_Icc.mp hq'.1).1
      by_cases hsub : s ⊆ q.primeFactors
      · exfalso
        apply hq'.2
        apply Finset.prod_primes_dvd q (fun p hp => (hsP p hp).prime)
        intro p hp
        exact Nat.dvd_of_mem_primeFactors (hsub hp)
      · simp [hsub]
    rw [h0, add_zero]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq1 := (Finset.mem_Icc.mp hq'.1).1
    have hsub : s ⊆ q.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors]
      refine ⟨hsP p hp, ?_, by omega⟩
      exact (Finset.dvd_prod_of_mem _ hp).trans hq'.2
    simp only [hsub, ↓reduceIte]
    exact mul_comm _ _
  have hprod : ∑ s ∈ P.powerset, ∏ p ∈ s, (2 / ((p : ℝ)) ^ 2) ≤ Real.exp 2 := by
    rw [← Finset.prod_one_add]
    refine (Real.prod_one_add_le_exp_sum P (fun i => by positivity)).trans ?_
    exact Real.exp_le_exp.mpr (t9_primes_sq X)
  have hH : 0 ≤ 1 + Real.log (X : ℝ) := by
    have := t9_harm X
    refine le_trans (Finset.sum_nonneg (fun m _ => by positivity)) this
  calc (∑ q ∈ Finset.Icc 1 X, (1 : ℝ) / ((q.totient : ℝ)))
      ≤ ∑ q ∈ Finset.Icc 1 X, ∑ s ∈ P.powerset, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_le_sum step1
    _ = ∑ s ∈ P.powerset, ∑ q ∈ Finset.Icc 1 X, (1 / (q : ℝ)) * (if s ⊆ q.primeFactors then w s else 0) :=
        Finset.sum_comm
    _ ≤ ∑ s ∈ P.powerset, (∏ p ∈ s, (2 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) :=
        Finset.sum_le_sum step2
    _ = (∑ s ∈ P.powerset, ∏ p ∈ s, (2 / ((p : ℝ)) ^ 2)) * (1 + Real.log (X : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp 2 * (1 + Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hprod hH

end Conjectures.Cuts.Task9dfeddd0bdf27dc9fc408a00_aux

open Conjectures.Cuts.Task9dfeddd0bdf27dc9fc408a00_aux in
theorem Conjectures.Cuts.Task9dfeddd0bdf27dc9fc408a00 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x3 * (↑x5 : ℝ) / Real.log (↑x5 : ℝ) ^ x1 ≥ ∑ x7 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, if Decidable.decide ((0 : ℕ) < {x8 ∈ x7.primeFactors | x5 ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ) := by
  intro x1 hx1
  refine ⟨2 * Real.exp 2, by positivity, 3, ?_⟩
  intro x5 hx5
  have hx5r : (3 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx5
  have hx5pos : (0 : ℝ) < (x5 : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log (x5 : ℝ) := by
    have h3 : (1 : ℝ) ≤ Real.log 3 := by
      have h : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h' := Real.log_le_log (Real.exp_pos 1) h
      rwa [Real.log_exp] at h'
    have hmono : Real.log (3 : ℝ) ≤ Real.log (x5 : ℝ) := Real.log_le_log (by norm_num) hx5r
    linarith
  have hL0 : (0 : ℝ) < Real.log (x5 : ℝ) := by linarith
  set L : ℝ := Real.log (x5 : ℝ) with hLdef
  set X : ℕ := ⌊(x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊ with hXdef
  have hrpow : (x5 : ℝ) ^ (3 / 5 : ℝ) ≤ (x5 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (x5 : ℝ)) (y := 3 / 5) (z := 1)
      (by linarith) (by norm_num)
    simpa using h
  have hXle : (X : ℝ) ≤ (x5 : ℝ) := by
    have h1 : (X : ℝ) ≤ (x5 : ℝ) ^ (3 / 5 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx5pos.le _)
    linarith
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (x5 : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (X : ℝ) := by
      rw [hXdef]; exact_mod_cast Nat.le_floor h1
    exact_mod_cast h2
  have hlogX : Real.log (X : ℝ) ≤ L := by
    have : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact Real.log_le_log this hXle
  have hsub : Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X ⊆ Finset.Icc 1 X :=
    Finset.Icc_subset_Icc (by omega) le_rfl
  have hsum : (∑ x7 ∈ Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X,
      (1 : ℝ) / ((x7.totient : ℝ))) ≤ Real.exp 2 * (1 + L) := by
    calc (∑ x7 ∈ Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X, (1 : ℝ) / ((x7.totient : ℝ)))
        ≤ ∑ x7 ∈ Finset.Icc 1 X, (1 : ℝ) / ((x7.totient : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _; positivity
      _ ≤ Real.exp 2 * (1 + Real.log (X : ℝ)) := t9_totient_harm X
      _ ≤ Real.exp 2 * (1 + L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hterm : ∀ x7 ∈ Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X,
      (if Decidable.decide ((0 : ℕ) < {x8 ∈ x7.primeFactors | x5 ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ))
      ≤ (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) := by
    intro x7 hx7
    have hx7pos : 0 < x7 := by
      have := (Finset.mem_Icc.mp hx7).1
      omega
    have hφ : (0 : ℝ) < ((x7.totient : ℝ)) := by
      exact_mod_cast Nat.totient_pos.mpr hx7pos
    have hLp : (0 : ℝ) < Real.log (x5 : ℝ) ^ (x1 + (2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
    have hpos : (0 : ℝ) < (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) := by
      positivity
    split_ifs
    · exact le_rfl
    · exact hpos.le
  have hkey : 1 + L ≤ 2 * L ^ (2 : ℝ) := by
    have h : 1 + L ≤ 2 * L ^ (2 : ℕ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) (by linarith : (0 : ℝ) ≤ 2 * L + 1)]
    rwa [← Real.rpow_two] at h
  calc (∑ x7 ∈ Finset.Icc (⌊(↑x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) ⌊(↑x5 : ℝ) ^ (3 / 5 : ℝ)⌋₊, if Decidable.decide ((0 : ℕ) < {x8 ∈ x7.primeFactors | x5 ^ (3 : ℕ) < x8 ^ (10 : ℕ)}.card) = Bool.true then (↑x5 : ℝ) / ((↑x7.totient : ℝ) * Real.log (↑x5 : ℝ) ^ (x1 + (2 : ℝ))) else (0 : ℝ))
      ≤ ∑ x7 ∈ Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X,
          (↑x5 : ℝ) / ((↑x7.totient : ℝ) * L ^ (x1 + (2 : ℝ))) := by
        apply Finset.sum_le_sum
        intro x7 hx7
        exact hterm x7 hx7
    _ = ((x5 : ℝ) / L ^ (x1 + (2 : ℝ))) *
          ∑ x7 ∈ Finset.Icc (⌊(x5 : ℝ) ^ (1 / 2 : ℝ)⌋₊ + (1 : ℕ)) X,
            (1 : ℝ) / ((x7.totient : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x7 hx7
        have hx7pos : 0 < x7 := by
          have := (Finset.mem_Icc.mp hx7).1
          omega
        have hφ : (0 : ℝ) < ((x7.totient : ℝ)) := by
          exact_mod_cast Nat.totient_pos.mpr hx7pos
        have hLp : (0 : ℝ) < L ^ (x1 + (2 : ℝ)) := Real.rpow_pos_of_pos hL0 _
        field_simp
    _ ≤ ((x5 : ℝ) / L ^ (x1 + (2 : ℝ))) * (Real.exp 2 * (1 + L)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ((x5 : ℝ) / L ^ (x1 + (2 : ℝ))) * (Real.exp 2 * (2 * L ^ (2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = 2 * Real.exp 2 * (x5 : ℝ) / L ^ x1 := by
        rw [Real.rpow_add hL0 x1 2]
        have hL2 : L ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
        have hLx : L ^ x1 ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
        field_simp
