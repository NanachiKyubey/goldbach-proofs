import Goldbach.Defs

/-!
# Goldbach.ModelCount, part 3: Euler-product bounds

Two convergent sums over squarefree numbers are bounded by finite Euler products, which in turn
are bounded by telescoping products over all integers:

* `∑_{r ≤ y, r odd squarefree} 1/φ(r)² ≤ ∏_{k ≥ 1} (1 + 1/(4k²)) ≤ 3/2`;
* `∑_{d ≤ Q, d squarefree} 1/(d φ(d)) ≤ ∏_{m ≥ 2} (1 + 1/(m(m-1))) ≤ 3`.

No estimate for Euler's totient is needed.
-/

namespace Goldbach.ModelCount

open Finset

/-- Euler-product inequality: a sum over squarefree numbers of a completely multiplicative
nonnegative weight is at most the product of `1 + f p` over any set containing the primes
involved. -/
lemma sum_prod_primeFactors_le (S P : Finset ℕ) (f : ℕ → ℝ)
    (hS : ∀ r ∈ S, Squarefree r) (hSP : ∀ r ∈ S, r.primeFactors ⊆ P) (hf : ∀ p ∈ P, 0 ≤ f p) :
    ∑ r ∈ S, ∏ p ∈ r.primeFactors, f p ≤ ∏ p ∈ P, (1 + f p) := by
  have hinj : Set.InjOn (fun r : ℕ => r.primeFactors) (S : Set ℕ) := by
    intro r hr r' hr' h
    have h' : r.primeFactors = r'.primeFactors := h
    calc r = ∏ p ∈ r.primeFactors, p :=
          (Nat.prod_primeFactors_of_squarefree (hS r (Finset.mem_coe.mp hr))).symm
      _ = ∏ p ∈ r'.primeFactors, p := by rw [h']
      _ = r' := Nat.prod_primeFactors_of_squarefree (hS r' (Finset.mem_coe.mp hr'))
  calc ∑ r ∈ S, ∏ p ∈ r.primeFactors, f p
      = ∑ A ∈ S.image (fun r : ℕ => r.primeFactors), ∏ p ∈ A, f p :=
        (Finset.sum_image (f := fun A : Finset ℕ => ∏ p ∈ A, f p) hinj).symm
    _ ≤ ∑ A ∈ P.powerset, ∏ p ∈ A, f p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro A hA
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
          exact Finset.mem_powerset.mpr (hSP r hr)
        · intro A hA _
          exact Finset.prod_nonneg fun p hp => hf p (Finset.mem_powerset.mp hA hp)
    _ = ∏ p ∈ P, (1 + f p) := (Finset.prod_one_add P).symm

/-- `φ(r) = ∏_{p ∣ r} (p - 1)` for squarefree `r`. -/
lemma totient_eq_prod_of_squarefree (r : ℕ) (hr : Squarefree r) :
    Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
  have h := Nat.totient_eq_div_primeFactors_mul r
  rw [Nat.prod_primeFactors_of_squarefree hr, Nat.div_self (Nat.pos_of_ne_zero hr.ne_zero),
    one_mul] at h
  exact h

/-! ## `∏ (1 + 1/(4k²)) ≤ 3/2` -/

lemma step_ineq_odd (x : ℝ) (hx : 0 ≤ x) :
    3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6)) := by
  have h1 : (4 * x + 6) ≠ 0 := by positivity
  have h2 : (4 * (x + 1) + 6) ≠ 0 := by positivity
  have h3 : (x + 2) ≠ 0 := by positivity
  have e : 3 / 2 * ((4 * (x + 1) + 5) / (4 * (x + 1) + 6))
      - 3 / 2 * ((4 * x + 5) / (4 * x + 6)) * (1 + (4 * (x + 2) ^ 2)⁻¹)
      = 3 / 2 * (4 * x + 14) / ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by
    field_simp
    ring
  have hnn : 0 ≤ 3 / 2 * (4 * x + 14) /
      ((4 * (x + 1) + 6) * (4 * x + 6) * (4 * (x + 2) ^ 2)) := by positivity
  linarith

lemma prod_one_add_inv_four_sq_le (K : ℕ) :
    ∏ k ∈ Icc 1 K, (1 + (4 * (k : ℝ) ^ 2)⁻¹) ≤ 3 / 2 := by
  have key : ∀ n : ℕ, ∏ k ∈ Icc 1 (n + 1), (1 + (4 * (k : ℝ) ^ 2)⁻¹)
      ≤ 3 / 2 * ((4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6)) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
      have hc : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hc, hc2]
      have hpos : (0 : ℝ) ≤ 1 + (4 * ((n : ℝ) + 2) ^ 2)⁻¹ := by positivity
      exact (mul_le_mul_of_nonneg_right ih hpos).trans (step_ineq_odd n (Nat.cast_nonneg n))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.prod_empty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (4 * (n : ℝ) + 5) / (4 * (n : ℝ) + 6) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

/-! ## `∏ (1 + 1/(m(m-1))) ≤ 3` -/

lemma step_ineq_all (x : ℝ) (hx : 0 ≤ x) :
    3 * ((x + 1) / (x + 2)) * (1 + ((x + 3) * (x + 2))⁻¹)
      ≤ 3 * ((x + 1 + 1) / (x + 1 + 2)) := by
  have h1 : (x + 2) ≠ 0 := by positivity
  have h2 : (x + 3) ≠ 0 := by positivity
  have h3 : (x + 1 + 2) ≠ 0 := by positivity
  have e : 3 * ((x + 1 + 1) / (x + 1 + 2))
      - 3 * ((x + 1) / (x + 2)) * (1 + ((x + 3) * (x + 2))⁻¹)
      = 3 / ((x + 2) ^ 2 * (x + 3)) := by
    field_simp
    ring
  have hnn : 0 ≤ 3 / ((x + 2) ^ 2 * (x + 3)) := by positivity
  linarith

lemma prod_one_add_inv_mul_pred_le (M : ℕ) :
    ∏ m ∈ Icc 2 M, (1 + ((m : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤ 3 := by
  have key : ∀ n : ℕ, ∏ m ∈ Icc 2 (n + 1 + 1), (1 + ((m : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
      ≤ 3 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1 + 1 + 1)]
      have hc : ((n + 1 + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      have hc1 : ((n + 1 + 1 + 1 - 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      have hc2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hc, hc1, hc2]
      have hpos : (0 : ℝ) ≤ 1 + (((n : ℝ) + 3) * ((n : ℝ) + 2))⁻¹ := by positivity
      exact (mul_le_mul_of_nonneg_right ih hpos).trans (step_ineq_all n (Nat.cast_nonneg n))
  rcases Nat.lt_or_ge M 2 with hM | hM
  · rw [Finset.Icc_eq_empty (by omega : ¬ 2 ≤ M), Finset.prod_empty]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 + 1 := ⟨M - 2, by omega⟩
    refine (key n).trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

/-! ## The two sums -/

/-- `∑_{r ≤ y, r odd squarefree} 1/φ(r)² ≤ 3/2`. -/
theorem sum_inv_totient_sq_odd_le (y : ℕ) :
    ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ ≤ 3 / 2 := by
  have hterm : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      (((Nat.totient r : ℝ)) ^ 2)⁻¹ = ∏ p ∈ r.primeFactors, ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro r hr
    have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.1
    rw [totient_eq_prod_of_squarefree r hsq, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_inv_distrib]
  have hsub : ∀ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
      r.primeFactors ⊆ (Icc 3 y).filter (fun p => ¬ 2 ∣ p) := by
    intro r hr p hp
    have hr' := Finset.mem_filter.mp hr
    have hr1 := Finset.mem_Icc.mp hr'.1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ r := Nat.le_of_dvd (by omega) hpd
    have hp2 : ¬ 2 ∣ p := fun h => hr'.2.2 (h.trans hpd)
    have hp2' := hpp.two_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple.trans hr1.2⟩, hp2⟩
  have h1 : ∑ r ∈ (Icc 1 y).filter (fun r => Squarefree r ∧ ¬ 2 ∣ r),
        (((Nat.totient r : ℝ)) ^ 2)⁻¹
      ≤ ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_prod_primeFactors_le _ _ (fun p => ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      (fun r hr => (Finset.mem_filter.mp hr).2.1) hsub (fun p _ => by positivity)
  have h2 : ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
      ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
    have hfp : ∀ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p),
        1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹ = 1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp3 := (Finset.mem_Icc.mp hp'.1).1
      have hp2 := hp'.2
      have hnat : p - 1 = 2 * (p / 2) := by omega
      have hcast : (((p - 1 : ℕ) : ℝ)) ^ 2 = 4 * ((p / 2 : ℕ) : ℝ) ^ 2 := by
        rw [hnat, Nat.cast_mul, mul_pow]
        norm_num
      rw [hcast]
    have hinj : Set.InjOn (fun p : ℕ => p / 2)
        (((Icc 3 y).filter (fun p => ¬ 2 ∣ p) : Finset ℕ) : Set ℕ) := by
      intro p hp p' hp' h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
      have h' : p / 2 = p' / 2 := h
      omega
    calc ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + ((((p - 1 : ℕ) : ℝ)) ^ 2)⁻¹)
        = ∏ p ∈ (Icc 3 y).filter (fun p => ¬ 2 ∣ p), (1 + (4 * ((p / 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.prod_congr rfl hfp
      _ = ∏ k ∈ ((Icc 3 y).filter (fun p => ¬ 2 ∣ p)).image (fun p : ℕ => p / 2),
            (1 + (4 * (k : ℝ) ^ 2)⁻¹) :=
          (Finset.prod_image (f := fun k : ℕ => (1 + (4 * (k : ℝ) ^ 2)⁻¹)) hinj).symm
      _ ≤ ∏ k ∈ Icc 1 y, (1 + (4 * (k : ℝ) ^ 2)⁻¹) := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀
          · intro k hk
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
            have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k _
            exact add_nonneg zero_le_one (by positivity)
          · intro k hk hks
            have hrec : 0 ≤ (4 * (k : ℝ) ^ 2)⁻¹ := by positivity
            linarith
  exact h1.trans (h2.trans (prod_one_add_inv_four_sq_le y))

/-- `∑_{d ≤ Q, d squarefree} 1/(d φ(d)) ≤ 3`. -/
theorem sum_inv_mul_totient_sqfree_le (Q : ℕ) :
    ∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
      ((d : ℝ) * (Nat.totient d : ℝ))⁻¹ ≤ 3 := by
  have hterm : ∀ d ∈ (Icc 1 Q).filter (fun d => Squarefree d),
      ((d : ℝ) * (Nat.totient d : ℝ))⁻¹
        = ∏ p ∈ d.primeFactors, ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹ := by
    intro d hd
    have hsq : Squarefree d := (Finset.mem_filter.mp hd).2
    have h1 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have h2 : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      rw [totient_eq_prod_of_squarefree d hsq, Nat.cast_prod]
    rw [h2, h1, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  have hsub : ∀ d ∈ (Icc 1 Q).filter (fun d => Squarefree d), d.primeFactors ⊆ Icc 2 Q := by
    intro d hd p hp
    have hd1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, (Nat.le_of_dvd (by omega) hpd).trans hd1.2⟩
  have h1 : ∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d), ((d : ℝ) * (Nat.totient d : ℝ))⁻¹
      ≤ ∏ p ∈ Icc 2 Q, (1 + ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹) := by
    rw [Finset.sum_congr rfl hterm]
    exact sum_prod_primeFactors_le _ _ (fun p => ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹)
      (fun d hd => (Finset.mem_filter.mp hd).2) hsub (fun p _ => by positivity)
  exact h1.trans (prod_one_add_inv_mul_pred_le Q)

end Goldbach.ModelCount
