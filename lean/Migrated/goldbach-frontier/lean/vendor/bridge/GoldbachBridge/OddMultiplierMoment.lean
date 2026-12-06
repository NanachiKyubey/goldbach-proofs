import GoldbachBridge.OddPrimeMultiplier

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- Averaging products indexed by odd prime divisors divides each nonnegative
local increment by its prime. -/
theorem odd_prime_divisor_weight_sum_le (N : ℕ) (b : ℕ → ℝ)
    (hb : ∀ p ∈ (Icc 3 N).filter Nat.Prime, 0 ≤ b p) :
    (∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors.filter (2 < ·), (1+b p)) ≤
      (N:ℝ) * ∏ p ∈ (Icc 3 N).filter Nat.Prime, (1+b p/(p:ℝ)) := by
  let S := (Icc 3 N).filter Nat.Prime
  let D (s : Finset ℕ) := ∏ p ∈ s, p
  let B (s : Finset ℕ) := ∏ p ∈ s, b p
  have expansion (n : ℕ) (hn : n ∈ Icc 1 N) :
      (∏ p ∈ n.primeFactors.filter (2 < ·), (1+b p)) =
        ∑ s ∈ S.powerset, if D s ∣ n then B s else 0 := by
    rw [prod_one_add, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [mem_powerset, mem_filter]
    constructor
    · intro hs
      have hf : s ⊆ n.primeFactors := fun p hp => (mem_filter.mp (hs hp)).1
      refine ⟨?_, (prod_dvd_prod_of_subset _ _ _ hf).trans (Nat.prod_primeFactors_dvd n)⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp (hs hp)).2,
        (Nat.le_of_mem_primeFactors (hf hp)).trans (mem_Icc.mp hn).2⟩,Nat.prime_of_mem_primeFactors (hf hp)⟩
    · rintro ⟨hs,hd⟩ p hp
      obtain ⟨hI,hp'⟩ := mem_filter.mp (hs hp)
      exact mem_filter.mpr ⟨hp'.mem_primeFactors ((dvd_prod_of_mem (fun p : ℕ => p) hp).trans hd)
        (Nat.ne_of_gt (mem_Icc.mp hn).1), (mem_Icc.mp hI).1⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ s ∈ S.powerset, if D s ∣ n then B s else 0 := sum_congr rfl expansion
    _ = ∑ s ∈ S.powerset, ((N / D s : ℕ):ℝ)*B s := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← Nat.Ioc_filter_dvd_card_eq_div]
      rfl
    _ ≤ ∑ s ∈ S.powerset, ((N:ℝ)/(D s : ℝ))*B s := by
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right Nat.cast_div_le ?_
      exact prod_nonneg fun p hp => hb p (mem_powerset.mp hs hp)
    _ = (N:ℝ) * ∏ p ∈ S, (1+b p/(p:ℝ)) := by
      rw [prod_one_add, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      simp only [D, B, Nat.cast_prod, prod_div_distrib]
      ring

/-- The square of the target-dependent odd prime multiplier has mean at most eight
over the first `N` positive integers, uniformly in `N`. -/
theorem oddPrimeMultiplier_sq_sum_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (oddPrimeMultiplier n)^2) ≤ 8*(N:ℝ) := by
  let S := (Icc 3 N).filter Nat.Prime
  let u (p : ℕ) := 1/((p:ℝ)-2)
  let b (p : ℕ) := (2+u p)*u p
  let t (p : ℕ) := 1/((p:ℝ)*((p:ℝ)-2))
  have h3 {p : ℕ} (hp : p ∈ S) : (3:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
  have hu {p : ℕ} (hp : p ∈ S) : 0 ≤ u p := one_div_nonneg.mpr (by linarith [h3 hp])
  have ht {p : ℕ} (hp : p ∈ S) : 0 ≤ t p :=
    one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith [h3 hp]))
  have hb (p : ℕ) (hp : p ∈ S) : 0 ≤ b p := mul_nonneg (by linarith [hu hp]) (hu hp)
  have local_bound (p : ℕ) (hp : p ∈ S) : 1+b p/(p:ℝ) ≤ (1+t p)^3 := by
    have hu1 : u p ≤ 1 := (div_le_one (by linarith [h3 hp])).mpr (by linarith [h3 hp])
    have hdiv : u p/(p:ℝ) = t p := by dsimp [u,t]; rw [div_div, mul_comm ((p:ℝ)-2)]
    have hb' : b p/(p:ℝ) ≤ 3*t p := by
      rw [show b p/(p:ℝ) = (2+u p)*t p by rw [←hdiv]; dsimp only [b]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hu1]) (ht hp)
    nlinarith only [hb', sq_nonneg (t p), pow_nonneg (ht hp) 3]
  have hEuler : (∏ p ∈ S, (1+b p/(p:ℝ))) ≤ 8 := by
    calc _ ≤ ∏ p ∈ S, (1+t p)^3 := prod_le_prod (fun p hp =>
             add_nonneg zero_le_one (div_nonneg (hb p hp) (Nat.cast_nonneg _)))
             local_bound
         _ = (∏ p ∈ S, (1+t p))^3 := by rw [prod_pow]
         _ ≤ (2:ℝ)^3 := pow_le_pow_left₀
             (prod_nonneg fun p hp => by linarith [ht hp])
             (finite_odd_local_product_le_two S (fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1)) 3
         _ = 8 := by norm_num
  calc
    _ = ∑ n ∈ Icc 1 N, ∏ p ∈ n.primeFactors.filter (2 < ·), (1+b p) := by
      refine sum_congr rfl fun n _ => ?_
      rw [oddPrimeMultiplier, ← prod_pow]
      refine prod_congr rfl fun p _ => ?_
      change (1+u p)^2 = 1+(2+u p)*u p
      ring
    _ ≤ (N:ℝ) * ∏ p ∈ S, (1+b p/(p:ℝ)) := odd_prime_divisor_weight_sum_le N b hb
    _ ≤ 8*(N:ℝ) := by simpa only [mul_comm (N:ℝ) 8] using
        mul_le_mul_of_nonneg_left hEuler (Nat.cast_nonneg N : (0:ℝ) ≤ N)

end GoldbachBridge.RoughReflection
