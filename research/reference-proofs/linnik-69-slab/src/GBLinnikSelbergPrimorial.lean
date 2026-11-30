import GBLinnikSelbergL1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset

namespace GBLinnikSelbergWeighted

private theorem card_sdiff_compare {s t : Finset ℕ} (h : s.card ≤ t.card) :
    (s \ t).card ≤ (t \ s).card := by
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  rw [inter_comm t s] at ht
  omega

private theorem product_small_le {S T : Finset ℕ} (hcard : T.card ≤ S.card) (k : ℕ) (hk : 0 < k)
    (hT : ∀ p ∈ T \ S, p ≤ k) (hS : ∀ p ∈ S \ T, k ≤ p) :
    (∏ p ∈ T,p) ≤ ∏ p ∈ S,p := by
  rw [← prod_inter_mul_prod_sdiff T S, ← prod_inter_mul_prod_sdiff S T, inter_comm T S]
  apply Nat.mul_le_mul_left
  have hpow : k ^ (T \ S).card ≤ k ^ (S \ T).card := by
    exact Nat.pow_le_pow_right hk (card_sdiff_compare hcard)
  refine (prod_le_prod hT).trans ?_
  simp only [prod_const]
  exact hpow.trans (by simpa using (prod_le_prod hS))

private theorem product_decreasing_le {S T : Finset ℕ} (hcard : S.card ≤ T.card)
    (w : ℕ → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hw : ∀ p ∈ S ∩ T, 0 ≤ w p)
    (hS : ∀ p ∈ S \ T, 0 ≤ w p ∧ w p ≤ c)
    (hT : ∀ p ∈ T \ S, c ≤ w p) :
    (∏ p ∈ S,w p) ≤ ∏ p ∈ T,w p := by
  rw [← prod_inter_mul_prod_sdiff S T, ← prod_inter_mul_prod_sdiff T S, inter_comm T S]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg hw)
  have hpow := pow_le_pow_right₀ hc (card_sdiff_compare hcard)
  have hs := prod_le_prod₀ (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2)
  have ht := prod_le_prod₀ (fun _ _ => zero_le_one.trans hc) hT
  rw [prod_const] at hs ht
  exact hs.trans (hpow.trans ht)

private def small25 : Finset ℕ :=
  {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109}

private def small26 : Finset ℕ := insert 113 small25
private theorem small25_card : small25.card = 25 := by decide
private theorem small26_card : small26.card = 26 := by decide
private theorem small26_bound : ∀ p ∈ small26, p ≤ 113 := by decide
private theorem small25_bound : ∀ p ∈ small25, 11 ≤ p ∧ p ≤ 109 := by decide

private theorem small25_complete (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p ≤ 109) :
    p ∈ small25 := by
  have h : ∀ q : Fin 110, q.val.Prime → 11 ≤ q.val → q.val ∈ small25 := by decide +kernel
  exact h ⟨p,by omega⟩ hp hlo

private theorem small26_complete (p : ℕ) (hp : p.Prime) (hlo : 11 ≤ p) (hhi : p ≤ 113) :
    p ∈ small26 := by
  have h : ∀ q : Fin 114, q.val.Prime → 11 ≤ q.val → q.val ∈ small26 := by decide +kernel
  exact h ⟨p,by omega⟩ hp hlo

set_option maxRecDepth 10000 in
private theorem small26_product : 2^144 < ∏ p ∈ small26, p := by decide +kernel

private noncomputable def eulerFactor (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ)-2)

private theorem eulerFactor_mono {p q : ℕ} (hp : 3 ≤ p) (h : p ≤ q) :
    eulerFactor q ≤ eulerFactor p := by
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hpq : (p:ℝ) ≤ q := by exact_mod_cast h
  unfold eulerFactor
  apply add_le_add_right
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem eulerFactor_ge {p : ℕ} (hp : 3 ≤ p) : 1 ≤ eulerFactor p := by
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  unfold eulerFactor
  have hh : 0 ≤ 1 / ((p:ℝ)-2) := one_div_nonneg.mpr (by linarith)
  linarith

private theorem small25_product :
    (∏ p ∈ small25, eulerFactor p) ≤ (2041:ℝ)/1000 := by
  norm_num [small25, eulerFactor, Finset.prod_insert]

/-- The exact finite Euler compensation budget for primes at least eleven,
using the twenty-five smallest possible primes. -/
theorem primeFactors_large_euler_le {n : ℕ} (hpos : 0 < n) (hn : n ≤ 2^144) :
    (∏ p ∈ n.primeFactors.filter (11 ≤ ·), (1 + 1 / ((p:ℝ)-2))) ≤ (2041:ℝ)/1000 := by
  let S := n.primeFactors.filter (11 ≤ ·)
  have hSp (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 11 ≤ p :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hcard : S.card ≤ 25 := by
    by_contra h
    have hs26 : small26.card ≤ S.card := by rw [small26_card]; omega
    have hprod := product_small_le hs26 113 (by decide)
      (fun p hp => small26_bound p (mem_sdiff.mp hp).1)
      (fun p hp => by
        obtain ⟨hS,hT⟩ := mem_sdiff.mp hp
        obtain ⟨hP,hlo⟩ := hSp p hS
        exact Nat.le_of_not_ge fun hhi => hT (small26_complete p hP hlo hhi))
    have hdiv : (∏ p ∈ S, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    exact (not_lt_of_ge hn) (small26_product.trans_le (hprod.trans (Nat.le_of_dvd hpos hdiv)))
  refine (product_decreasing_le (small25_card ▸ hcard) eulerFactor (eulerFactor 109)
    (eulerFactor_ge (by decide)) ?_ ?_ ?_).trans small25_product
  · intro p hp
    exact zero_le_one.trans (eulerFactor_ge (by have := (hSp p (mem_inter.mp hp).1).2; omega))
  · intro p hp
    obtain ⟨hS,hT⟩ := mem_sdiff.mp hp
    obtain ⟨hP,hlo⟩ := hSp p hS
    have hhi : 109 ≤ p := Nat.le_of_not_ge fun h => hT (small25_complete p hP hlo h)
    exact ⟨zero_le_one.trans (eulerFactor_ge (by omega)),eulerFactor_mono (by decide) hhi⟩
  · intro p hp
    obtain ⟨hlo,hhi⟩ := small25_bound p (mem_sdiff.mp hp).1
    exact eulerFactor_mono (by omega) hhi

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.primeFactors_large_euler_le

namespace GBLinnikSelbergWeighted

def smallShiftPrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (· < 11)
def smallShiftMask (n : ℕ) : ℕ := ∏ p ∈ smallShiftPrimes n, p
noncomputable def smallShiftFactor (n : ℕ) : ℝ := ∏ p ∈ smallShiftPrimes n, (1 + 1 / ((p:ℝ)-2))

theorem smallShiftMask_dvd (n : ℕ) : smallShiftMask n ∣ n := by
  unfold smallShiftMask smallShiftPrimes
  exact (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

theorem all_euler_le_small_large {n : ℕ} (hn : 0 < n) (hmax : n ≤ 2^144) :
    (∏ p ∈ n.primeFactors, (1 + 1 / ((p:ℝ)-2))) ≤ smallShiftFactor n * (2041:ℝ)/1000 := by
  unfold smallShiftFactor smallShiftPrimes
  have hex : ∀ p, (¬ p < 11) ↔ 11 ≤ p := by omega
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 11), div_eq_mul_inv, mul_assoc]
  simp only [hex]
  apply mul_le_mul_of_nonneg_left
  · simpa [div_eq_mul_inv] using primeFactors_large_euler_le hn hmax
  · apply prod_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hden : (0 : ℝ) ≤ (p:ℝ)-2 := by
      have h : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp'.two_le
      linarith
    have h : 0 ≤ 1 / ((p:ℝ)-2) := one_div_nonneg.mpr hden
    linarith

private theorem smallShiftPrimes_subset {n : ℕ} (hn : Odd n) :
    smallShiftPrimes n ⊆ ({3,5,7} : Finset ℕ) := by
  intro p hp
  obtain ⟨hp, hp11⟩ := mem_filter.mp hp
  have hpri := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have h : ∀ p : Fin 11, p.val.Prime → p.val ≠ 2 → p.val ∈ ({3,5,7} : Finset ℕ) := by decide
  exact h ⟨p,hp11⟩ hpri hp2

private def maskRows : List (ℕ × ℕ × ℕ) :=
  [(1,1,1),(3,2,1),(5,4,3),(15,8,3),(7,6,5),(21,12,5),(35,24,15),(105,48,15)]

private theorem powerset_rows :
    ∀ S ∈ ({3,5,7} : Finset ℕ).powerset, ∃ k ∈ maskRows,
      ((∏ p ∈ S,p) = k.1) ∧
      ((∏ p ∈ S, ((p:ℚ)-1)/((p:ℚ)-2)) = (k.2.1:ℚ)/k.2.2) := by
  decide +kernel

/-- Every odd shift yields exactly one of the eight directed certificate masks. -/
theorem smallShift_mask_row {n : ℕ} (hn : Odd n) :
    ∃ k ∈ ([(1,1,1),(3,2,1),(5,4,3),(15,8,3),(7,6,5),(21,12,5),(35,24,15),(105,48,15)]
      : List (ℕ × ℕ × ℕ)),
      smallShiftMask n = k.1 ∧ smallShiftFactor n = (k.2.1:ℝ)/k.2.2 := by
  obtain ⟨k,hk,hmask,hFac⟩ := powerset_rows _ (mem_powerset.mpr (smallShiftPrimes_subset hn))
  refine ⟨k,hk,hmask,?_⟩
  unfold smallShiftFactor
  have hFac' : (∏ p ∈ smallShiftPrimes n, ((p:ℝ)-1)/((p:ℝ)-2)) =
      (k.2.1:ℝ)/k.2.2 := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) hFac
    push_cast at h
    exact h
  rw [← hFac']
  apply prod_congr rfl
  intro p hp
  have hps := smallShiftPrimes_subset hn hp
  simp only [mem_insert,mem_singleton] at hps
  rcases hps with (rfl|rfl|rfl) <;> norm_num

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.all_euler_le_small_large
#print axioms GBLinnikSelbergWeighted.smallShift_mask_row
