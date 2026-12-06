import GoldbachBridge.ProgressionPairs

namespace GoldbachBridge.RoughReflection

open Finset

/-- The part of the binary Goldbach singular series that depends on the odd prime
divisors of the target. -/
noncomputable def oddPrimeMultiplier (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (2 < ·), (1 + 1 / ((p : ℝ)-2))

theorem one_le_oddPrimeMultiplier (n : ℕ) : 1 ≤ oddPrimeMultiplier n := by
  apply Finset.one_le_prod
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr h.le))

/-- Extending the local Euler product to every integer from 3 to `N` gives a
telescoping product with the exact endpoint `2*(N-1)/N`. -/
theorem integer_local_product_telescope (N : ℕ) (hN : 2 ≤ N) :
    (∏ k ∈ Icc 3 N, (1 + 1 / ((k : ℝ)*((k : ℝ)-2)))) = 2*((N : ℝ)-1)/N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega) _, ih]
    push_cast
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (n : ℝ) ≠ 0 := by linarith
    have hn₁ : (n : ℝ)+1 ≠ 0 := by linarith
    have hn₂ : (n : ℝ)+1-2 ≠ 0 := by linarith
    field_simp
    ring

/-- Every finite subproduct over integers greater than two is bounded by two.
This includes the reciprocal local factors of the twin-prime Euler product. -/
theorem finite_odd_local_product_le_two (s : Finset ℕ) (hs : ∀ k ∈ s, 2 < k) :
    (∏ k ∈ s, (1 + 1 / ((k : ℝ)*((k : ℝ)-2)))) ≤ 2 := by
  let N := s.sup id
  have hsub : s ⊆ Icc 3 N := fun p hp => mem_Icc.mpr ⟨hs p hp, Finset.le_sup (f := id) hp⟩
  have local_ge {p : ℕ} (hp : p ∈ Icc 3 N) : 1 ≤ 1+1/((p : ℝ)*((p : ℝ)-2)) := by
    have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
  calc
    _ ≤ ∏ k ∈ Icc 3 N, (1 + 1 / ((k : ℝ)*((k : ℝ)-2))) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun _ hp => zero_le_one.trans (local_ge (hsub hp))) (fun _ hp _ => local_ge hp)
    _ ≤ 2 := by
      by_cases hN : 2 ≤ N
      · rw [integer_local_product_telescope N hN]
        apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).mpr
        linarith
      · simp [Finset.Icc_eq_empty_of_lt (by omega : N < 3)]

/-- The target-dependent multiplier has total mass at most `2N` on the first
`N` positive integers. Each subset of odd primes contributes on exactly the multiples
of its squarefree product. -/
theorem oddPrimeMultiplier_sum_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, oddPrimeMultiplier n) ≤ 2*(N : ℝ) := by
  classical
  let S := (Icc 3 N).filter Nat.Prime
  let w := fun p : ℕ => 1 / ((p : ℝ)-2)
  let D := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ∏ p ∈ t, w p
  have hw {p : ℕ} (hp : p ∈ Icc 3 N) : 0 ≤ w p := by
    have h : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    exact one_div_nonneg.mpr (by linarith)
  have expansion (n : ℕ) (hn : n ∈ Icc 1 N) :
      oddPrimeMultiplier n = ∑ t ∈ S.powerset, if D t ∣ n then W t else 0 := by
    rw [oddPrimeMultiplier, prod_one_add, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [mem_powerset, mem_filter]
    constructor
    · intro ht
      have ht' : t ⊆ n.primeFactors := fun p hp => (mem_filter.mp (ht hp)).1
      refine ⟨?_, (prod_dvd_prod_of_subset _ _ _ ht').trans (Nat.prod_primeFactors_dvd n)⟩
      intro p hp
      have hhigh := (mem_filter.mp (ht hp)).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hhigh, (Nat.le_of_mem_primeFactors (ht' hp)).trans
        (mem_Icc.mp hn).2⟩, Nat.prime_of_mem_primeFactors (ht' hp)⟩
    · rintro ⟨ht,hd⟩ p hp
      obtain ⟨hI,hprime⟩ := mem_filter.mp (ht hp)
      have hn₀ : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      exact mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero hn₀).mpr
        ⟨hprime, (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).trans hd⟩, (mem_Icc.mp hI).1⟩
  have multiples (t : Finset ℕ) :
      (∑ n ∈ Icc 1 N, if D t ∣ n then W t else 0) = ((N / D t : ℕ) : ℝ)*W t := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Nat.Ioc_filter_dvd_card_eq_div]
    rfl
  have hEuler (t : Finset ℕ) :
      W t / (D t : ℝ) = ∏ p ∈ t, w p/(p : ℝ) := by
    simp only [D, W, Nat.cast_prod, prod_div_distrib]
  have local_eq (p : ℕ) : 1+w p/(p : ℝ) = 1+1/((p : ℝ)*((p : ℝ)-2)) := by
    dsimp only [w]
    rw [div_div, mul_comm ((p : ℝ)-2)]
  have hprod : (∏ p ∈ S, (1+w p/(p : ℝ))) ≤ 2 := by
    simp_rw [local_eq]
    exact finite_odd_local_product_le_two S fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ t ∈ S.powerset, if D t ∣ n then W t else 0 :=
      sum_congr rfl expansion
    _ = ∑ t ∈ S.powerset, ((N / D t : ℕ) : ℝ)*W t := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun t _ => multiples t
    _ ≤ ∑ t ∈ S.powerset, ((N : ℝ)/(D t : ℝ))*W t := by
      apply sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_right Nat.cast_div_le
        (prod_nonneg fun p hp => hw (mem_filter.mp (mem_powerset.mp ht hp)).1)
    _ = (N : ℝ) * ∏ p ∈ S, (1+w p/(p : ℝ)) := by
      rw [prod_one_add, mul_sum]
      exact sum_congr rfl fun t _ => by rw [← hEuler]; ring
    _ ≤ 2*(N : ℝ) := by
      simpa only [mul_comm (N : ℝ) 2] using mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg N)

end GoldbachBridge.RoughReflection
