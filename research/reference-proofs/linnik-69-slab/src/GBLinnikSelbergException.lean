import GBLinnikSelbergSieveModel
import GBLinnikMajorAnalyticCompactInduced

namespace GBLinnikSelbergWeighted
open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- The exceptional contribution of removed prime powers costs only
ω(P)·log N after extracting the common log N. -/
theorem prime_pair_split (I : Finset ℕ) (w : ℕ → ℝ) (h N P : ℕ)
    (hN : 0 < N) (hP : 0 < P)
    (hI : ∀ n ∈ I, n+h ≤ N)
    (hw : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) :
    (∑ n ∈ I, Λ n * w n * Λ (n+h)) ≤
      Real.log (N:ℝ) * ((∑ n ∈ I, if (n+h).Coprime P then Λ n * w n else 0) +
        (P.primeFactors.card:ℝ) * Real.log (N:ℝ)) := by
  classical
  let L := Real.log (N:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have hΛ (k : ℕ) (hk : k ≤ N) : Λ k ≤ L := by
    by_cases h0 : k=0
    · simpa [h0] using hL
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
        (by exact_mod_cast hk))
  have hshifted : (∑ n ∈ I, if (n+h).Coprime P then 0 else Λ (n+h)) ≤
      (P.primeFactors.card:ℝ) * L := by
    let J := (I.map (shiftEmbedding h)).filter (fun m => ¬m.Coprime P)
    have hset : J ⊆ (range (N+1)).filter (fun m => ¬m.Coprime P) := by
      intro m hm
      obtain ⟨hmI,hmP⟩ := mem_filter.mp hm
      obtain ⟨n,hn,rfl⟩ := mem_map.mp hmI
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hI n hn)),hmP⟩
    calc
      _ = ∑ m ∈ J, Λ m := by
        rw [show J = (I.map (shiftEmbedding h)).filter (fun m => ¬m.Coprime P) by rfl,
          sum_filter, sum_map]
        apply sum_congr rfl
        intro n hn
        change (if (n+h).Coprime P then 0 else Λ (n+h)) =
          (if ¬(n+h).Coprime P then Λ (n+h) else 0)
        split_ifs <;> simp_all
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hset (fun _ _ _ => vonMangoldt_nonneg)).trans
        (GBLinnikMajorAnalyticCompactInduced.sum_vonMangoldt_not_coprime_le P N hP hN)
  calc
    _ ≤ ∑ n ∈ I, (L * ((if (n+h).Coprime P then Λ n * w n else 0) +
             (if (n+h).Coprime P then 0 else Λ (n+h)))) := by
      apply sum_le_sum
      intro n hn
      have hA : 0 ≤ Λ n * w n := mul_nonneg vonMangoldt_nonneg (hw n)
      have hB : 0 ≤ Λ (n+h) := vonMangoldt_nonneg
      by_cases hc : (n+h).Coprime P
      · rw [if_pos hc, if_pos hc, add_zero]
        exact (mul_le_mul_of_nonneg_left (hΛ _ (hI n hn)) hA).trans_eq (mul_comm _ _)
      · rw [if_neg hc, if_neg hc, zero_add]
        have hW : Λ n * w n ≤ L := by
          calc
            _ ≤ Λ n * 1 := mul_le_mul_of_nonneg_left (hw1 n) vonMangoldt_nonneg
            _ = Λ n := mul_one _
            _ ≤ L := hΛ n ((Nat.le_add_right _ _).trans (hI n hn))
        exact mul_le_mul_of_nonneg_right hW hB
    _ = L * ((∑ n ∈ I, if (n+h).Coprime P then Λ n * w n else 0) +
        (∑ n ∈ I, if (n+h).Coprime P then 0 else Λ (n+h))) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hshifted _) hL

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.prime_pair_split
