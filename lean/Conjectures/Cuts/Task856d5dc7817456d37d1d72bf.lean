import Mathlib

/-!
Elementary prime-power contamination bound.

For k in the window, Λ(k) Λ(n - k) and the prime-log product agree when k and n - k are both
prime, and the prime-log product is nonnegative. Otherwise one factor is a non-prime value of Λ
and the other factor is at most log n. Summing, the difference is at most
log n · (A + B), where A and B are sums of Λ over non-primes up to n (B after reflecting
k to n - k), each at most ψ(n) - θ(n) ≤ 2 √n log n. This gives 4 √n (log n)^2.
-/

namespace Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux

open Finset

theorem lam_le_log (M k : ℕ) (hk : k ≤ M) :
    ArithmeticFunction.vonMangoldt k ≤ Real.log M := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg M
  · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)

theorem nonprime_sum_le (M : ℕ) :
    ∑ j ∈ range (M + 1), (if ¬ j.Prime then ArithmeticFunction.vonMangoldt j else 0)
      ≤ Chebyshev.psi M - Chebyshev.theta M := by
  rw [← sum_filter, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have hsub : (range (M + 1)).filter (fun n => ¬ n.Prime) ⊆
      insert 0 ((Ioc 0 M).filter (fun n => ¬ n.Prime)) := by
    intro n hn
    simp only [mem_filter, mem_range, mem_insert, mem_Ioc] at hn ⊢
    obtain ⟨h1, h2⟩ := hn
    by_cases h0 : n = 0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
  calc ∑ n ∈ range (M + 1) with ¬ n.Prime, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ insert 0 ((Ioc 0 M).filter (fun n => ¬ n.Prime)),
          ArithmeticFunction.vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = ∑ n ∈ Ioc 0 M with ¬ n.Prime, ArithmeticFunction.vonMangoldt n := by
        rw [sum_insert (by simp)]
        simp

end Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux

theorem Conjectures.Cuts.Task856d5dc7817456d37d1d72bf : (∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → (∑ x3 ∈ Finset.Ico (x1 / (2 : ℕ)) (x1 / (2 : ℕ) + x1 / (8 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x1 - x3) - ∑ x3 ∈ Finset.Ico (x1 / (2 : ℕ)) (x1 / (2 : ℕ) + x1 / (8 : ℕ)), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime (x1 - x3) then Real.log ↑(x1 - x3) else (0 : ℝ)) ≤ (8 : ℝ) * √↑x1 * Real.log ↑x1 ^ (2 : ℕ)) := by
  intro n hn
  open Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux in
  have hI : ∀ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8), k ≤ n := by
    intro k hk
    have := (Finset.mem_Ico.mp hk).2
    omega
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL : ∀ k, 0 ≤ ArithmeticFunction.vonMangoldt k :=
    fun _ => ArithmeticFunction.vonMangoldt_nonneg
  set g : ℕ → ℝ := fun j => if ¬ j.Prime then ArithmeticFunction.vonMangoldt j else 0 with hg
  have hg0 : ∀ j, 0 ≤ g j := by
    intro j
    simp only [hg]
    split_ifs <;> first | exact hL j | exact le_refl _
  rw [← Finset.sum_sub_distrib]
  have hpt : ∀ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8),
      ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (n - k)
        - (if Nat.Prime k then Real.log k else 0)
          * (if Nat.Prime (n - k) then Real.log ((n - k : ℕ) : ℝ) else 0)
        ≤ Real.log n * g k + Real.log n * g (n - k) := by
    intro k hk
    have hkn := hI k hk
    have hk1 := Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux.lam_le_log n k hkn
    have hk2 := Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux.lam_le_log n (n - k)
      (Nat.sub_le n k)
    have hgk := hg0 k
    have hgj := hg0 (n - k)
    by_cases hpk : Nat.Prime k
    · by_cases hpj : Nat.Prime (n - k)
      · rw [if_pos hpk, if_pos hpj, ArithmeticFunction.vonMangoldt_apply_prime hpk,
          ArithmeticFunction.vonMangoldt_apply_prime hpj, sub_self]
        positivity
      · have hgj' : g (n - k) = ArithmeticFunction.vonMangoldt (n - k) := by
          simp only [hg, if_pos hpj]
        rw [if_pos hpk, if_neg hpj, mul_zero, sub_zero, hgj']
        have := mul_le_mul_of_nonneg_right hk1 (hL (n - k))
        nlinarith [mul_nonneg hlogn hgk]
    · have hgk' : g k = ArithmeticFunction.vonMangoldt k := by
        simp only [hg, if_pos hpk]
      rw [if_neg hpk, zero_mul, sub_zero, hgk']
      have := mul_le_mul_of_nonneg_left hk2 (hL k)
      nlinarith [mul_nonneg hlogn hgj]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hA : ∑ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8), g k
      ≤ Chebyshev.psi n - Chebyshev.theta n := by
    refine le_trans ?_ (Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux.nonprime_sum_le n)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hI k hk))
    · intro j _ _
      exact hg0 j
  have hB : ∑ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8), g (n - k)
      ≤ Chebyshev.psi n - Chebyshev.theta n := by
    refine le_trans ?_ (Conjectures.Cuts.Task856d5dc7817456d37d1d72bfAux.nonprime_sum_le n)
    rw [← Finset.sum_image (g := fun k => n - k) (f := g)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k))
      · intro j _ _
        exact hg0 j
    · intro a ha b hb hab
      have ha' := hI a ha
      have hb' := hI b hb
      simp only at hab
      omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hD := Chebyshev.psi_sub_theta_le hn1
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  calc Real.log n * ∑ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8), g k
        + Real.log n * ∑ k ∈ Finset.Ico (n / 2) (n / 2 + n / 8), g (n - k)
      ≤ Real.log n * (2 * Real.sqrt n * Real.log n)
        + Real.log n * (2 * Real.sqrt n * Real.log n) := by
        gcongr
        · exact hA.trans hD
        · exact hB.trans hD
    _ = 4 * Real.sqrt n * Real.log n ^ 2 := by ring
    _ ≤ 8 * Real.sqrt n * Real.log n ^ 2 := by
        have : 0 ≤ Real.sqrt n * Real.log n ^ 2 := by positivity
        nlinarith
