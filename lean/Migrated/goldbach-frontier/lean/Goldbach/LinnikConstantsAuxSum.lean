import Goldbach.LinnikConstantsAuxEstimates

/-! Cesàro averaging of the order weights, with an elementary discrete remainder. -/

namespace Goldbach.Linnik

open Finset
open scoped Classical
noncomputable section

private lemma telescope_Ico (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ico a b, (g i - g (i + 1))) = g a - g b := by
  rw [sum_Ico_eq_sum_range]
  have h := Finset.sum_range_sub (fun i => g (a + i)) (b - a)
  simpa [Nat.add_assoc, Nat.add_sub_of_le hab, neg_sub] using congrArg Neg.neg h

private lemma log_remainder_step {i : ℕ} (hi : 0 < i) :
    Real.log i * ((1 : ℝ) / i - 1 / ((i : ℝ) + 1)) ≤
      (1 + Real.log i) / i - (1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1) := by
  have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have hi1 : 0 < (i : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hi1 hiR)
  rw [Real.log_div hi1.ne' hiR.ne'] at h
  have hh : ((i : ℝ) + 1) / (i : ℝ) - 1 = 1 / (i : ℝ) := by field_simp; ring
  rw [hh] at h
  have hmul := (le_div_iff₀ hiR).mp h
  field_simp [hiR, hi1]
  nlinarith

private lemma partial_order_remainder (growth : lk_order_growth) (D : Finset ℕ)
    (hD : ∀ d ∈ D, eligible d) (T : ℕ) (hT : 2 ^ 14 ≤ T) :
    (∑ d ∈ D, hWeight d / (max T (ord d) : ℕ)) ≤
      12 * (1 + Real.log T) / T := by
  let m := max T (D.sup ord)
  have hTm : T ≤ m := le_max_left _ _
  have hm (d : ℕ) (hd : d ∈ D) : ord d ≤ m :=
    (le_sup (f := ord) hd).trans (le_max_right _ _)
  have hpref (i : ℕ) (hi : T ≤ i) :
      (∑ d ∈ D.filter (fun d => ord d ≤ i), hWeight d) ≤ 12 * Real.log i := by
    apply le_trans _ (growth i (hT.trans hi))
    unfold orderPrefix
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hd, ho⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr (ord_le_index (hD d hd) ho), hD d hd, ho⟩
    · intro d _ _
      exact hWeight_nonneg d
  have hT0 : 0 < T := by omega
  let g : ℕ → ℝ := fun i => 1 / (i : ℝ)
  let G : ℕ → ℝ := fun i => (1 + Real.log i) / (i : ℝ)
  have he (d : ℕ) (hd : d ∈ D) :
      hWeight d / (max T (ord d) : ℕ) =
        (∑ i ∈ Ico T m, if ord d ≤ i then hWeight d * (g i - g (i + 1)) else 0) +
        hWeight d / (m : ℝ) := by
    have hfilter : (Ico T m).filter (fun i => ord d ≤ i) = Ico (max T (ord d)) m := by
      ext i
      simp only [mem_filter, mem_Ico, max_le_iff]
      tauto
    rw [← sum_filter, hfilter, ← mul_sum, telescope_Ico g (max_le hTm (hm d hd))]
    simp [g, div_eq_mul_inv, mul_sub]
  calc
    _ = ∑ i ∈ Ico T m, (∑ d ∈ D.filter (fun d => ord d ≤ i), hWeight d) *
        (g i - g (i + 1)) + (∑ d ∈ D, hWeight d) / (m : ℝ) := by
      rw [sum_congr rfl he, sum_add_distrib, sum_comm, Finset.sum_div]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul, sum_filter]
    _ ≤ (∑ i ∈ Ico T m, 12 * (G i - G (i + 1))) + 12 * G m := by
      apply add_le_add
      · apply sum_le_sum
        intro i hi
        have hTi := (mem_Ico.mp hi).1
        have hi0 := hT0.trans_le hTi
        have hiR : (0 : ℝ) < i := Nat.cast_pos.mpr hi0
        calc
          _ ≤ 12 * Real.log i * (g i - g (i + 1)) := by
            apply mul_le_mul_of_nonneg_right (hpref i hTi)
            dsimp [g]
            push_cast
            exact sub_nonneg.mpr (one_div_le_one_div_of_le hiR (by linarith))
          _ ≤ _ := by
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa [G, g] using log_remainder_step hi0
      · have hfull : D.filter (fun d => ord d ≤ m) = D := filter_true_of_mem hm
        have hmass := hpref m hTm
        rw [hfull] at hmass
        unfold G
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith
    _ = _ := by
      rw [← mul_sum, telescope_Ico G hTm]
      dsimp [G]
      ring

private lemma card_Icc_dvd (T o : ℕ) :
    ((Icc 1 T).filter (fun k => o ∣ k)).card = T / o := by
  have he : Icc 1 T = (range (T + 1)).filter (· ≠ 0) := by
    ext k
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [he, filter_filter]
  exact Nat.card_multiples' T o

private lemma order_inverse_le (T o : ℕ) (hT : 0 < T) (ho : 0 < o) :
    (1 : ℝ) / o ≤ ((T / o : ℕ) : ℝ) / T + 1 / (max T o : ℕ) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ho' : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  by_cases h : o ≤ T
  · rw [max_eq_left h, ← add_div]
    have hd := Nat.div_add_mod T o
    have hr := Nat.mod_lt T ho
    have hle : T ≤ (T / o + 1) * o := by nlinarith
    rw [div_le_div_iff₀ ho' hT', one_mul]
    exact_mod_cast hle
  · rw [max_eq_right (by omega : T ≤ o)]
    exact le_add_of_nonneg_left (by positivity)

private lemma cesaro_le (T : ℕ) (growth : lk_order_growth) (hT : 2 ^ 14 ≤ T)
    (s : Finset ℕ) :
    (∑ d ∈ s, orderTerm d) ≤ (∑ k ∈ Icc 1 T, localMass (2 ^ k - 1)) / T +
      12 * (1 + Real.log T) / T := by
  let D := s.filter eligible
  have hD (d : ℕ) (hd : d ∈ D) : eligible d := (mem_filter.mp hd).2
  have hT0 : 0 < T := by omega
  have hcut : (∑ d ∈ s, orderTerm d) = ∑ d ∈ D, orderTerm d := by
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd hnot
    have he : ¬eligible d := fun h => hnot (mem_filter.mpr ⟨hd, h⟩)
    simp [orderTerm, hWeight, he]
  have hswap : (∑ d ∈ D, hWeight d * ((T / ord d : ℕ) : ℝ)) =
      ∑ k ∈ Icc 1 T, (∑ d ∈ D.filter (fun d => ord d ∣ k), hWeight d) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_Icc_dvd, mul_comm]
  have hterm (k : ℕ) (hk : k ∈ Icc 1 T) :
      (∑ d ∈ D.filter (fun d => ord d ∣ k), hWeight d) ≤ localMass (2 ^ k - 1) := by
    unfold localMass
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hWeight_nonneg d)
    intro d hd
    have hpos : 0 < (2 : ℕ) ^ k - 1 :=
      Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by have := (mem_Icc.mp hk).1; omega))
    exact Nat.mem_divisors.mpr ⟨ord_dvd_iff.mp (mem_filter.mp hd).2, hpos.ne'⟩
  calc
    _ = ∑ d ∈ D, orderTerm d := hcut
    _ ≤ ∑ d ∈ D, (hWeight d * ((T / ord d : ℕ) : ℝ) / T +
        hWeight d / (max T (ord d) : ℕ)) := by
      apply sum_le_sum
      intro d hd
      have H := mul_le_mul_of_nonneg_left (order_inverse_le T (ord d) hT0 (ord_pos (hD d hd).1))
        (hWeight_nonneg d)
      simpa [orderTerm, mul_add, mul_div_assoc, div_eq_mul_inv, mul_assoc] using H
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.sum_div, hswap]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (sum_le_sum hterm) (Nat.cast_nonneg _)
      · exact partial_order_remainder growth D hD T hT

private lemma sample_missing_bound (k : ℕ) (hk : 1 ≤ k) (hkT : k ≤ 16384) :
    localMass (2 ^ k - 1) ≤ orderSample 131072 k * (1 + (k : ℝ) / (2228190 - 16384)) := by
  let n := 2 ^ k - 1
  let s := n.primeFactors.filter (2 < ·)
  let small := s.filter (· ≤ 131072)
  let large := s.filter (fun p => ¬p ≤ 131072)
  have hn : 0 < n := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))
  have hs : small = (Icc 3 131072).filter (fun p => p.Prime ∧ ord p ∣ k) := by
    ext p
    simp only [small, s, mem_filter, mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hp, hd, _⟩, h₂⟩, hP⟩
      exact ⟨⟨h₂, hP⟩, hp, ord_dvd_iff.mpr hd⟩
    · rintro ⟨⟨h₃, hP⟩, hp, hd⟩
      exact ⟨⟨⟨hp, ord_dvd_iff.mp hd, hn.ne'⟩, h₃⟩, hP⟩
  have hlarge p (hp : p ∈ large) : p ∈ n.primeFactors ∧ 131072 < p := by
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).1, lt_of_not_ge hp'⟩
  have hcard := prime_count_log_le (s := large) hn.ne' (fun p hp => (hlarge p hp).1)
    (show (0 : ℝ) < 131072 by norm_num)
    (fun p hp => by exact_mod_cast (hlarge p hp).2.le)
  have hlog : Real.log n ≤ (k : ℝ) * Real.log 2 := by
    calc
      _ ≤ Real.log (((2 : ℕ) ^ k : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast Nat.sub_le _ _)
      _ = _ := by simp [Real.log_pow]
  have hlogP : Real.log 131072 = 17 * Real.log 2 := by
    rw [show (131072 : ℝ) = (2 : ℝ) ^ (17 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hcard' : (large.card : ℝ) ≤ (k : ℝ) / 17 := by
    rw [hlogP] at hcard
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 17)).mpr
    have h : (large.card : ℝ) * 17 * Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
      simpa only [mul_assoc] using hcard.trans hlog
    exact le_of_mul_le_mul_right h (Real.log_pos (by norm_num))
  have hl : (∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2))) ≤ Real.exp ((k : ℝ) / 2228190) := by
    refine (prod_one_add_le_exp _ _ ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro p hp
      have hp' : (131072 : ℝ) < p := by exact_mod_cast (hlarge p hp).2
      exact div_nonneg zero_le_one (by linarith)
    · calc
        _ ≤ ∑ _p ∈ large, (1 : ℝ) / 131070 := by
          apply sum_le_sum
          intro p hp
          have hp' : (131072 : ℝ) < p := by exact_mod_cast (hlarge p hp).2
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ = (large.card : ℝ) * (1 / 131070) := by simp
        _ ≤ (k : ℝ) / 17 * (1 / 131070) :=
          mul_le_mul_of_nonneg_right hcard' (by norm_num)
        _ = _ := by ring
  have hkR : (k : ℝ) ≤ 16384 := by exact_mod_cast hkT
  have hExp : Real.exp ((k : ℝ) / 2228190) ≤ 1 + (k : ℝ) / (2228190 - 16384) := by
    refine (Real.exp_bound_div_one_sub_of_interval (x := (k : ℝ) / 2228190)
      (by positivity) (by linarith)).trans ?_
    have hpos : 0 < (2228190 : ℝ) - k := by linarith
    calc
      _ = 1 + (k : ℝ) / (2228190 - k) := by
        field_simp [show (1 : ℝ) - k / 2228190 ≠ 0 by linarith, hpos.ne']
        ring
      _ ≤ _ := by
        refine add_le_add le_rfl ?_
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg k)
          (by norm_num : (0 : ℝ) < 2228190 - 16384) (by linarith)
  calc
    localMass n = ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 2)) := by
      unfold localMass hWeight
      rw [← sum_filter, sum_squarefree_divisors _ hn.ne']
    _ = (∏ p ∈ small, (1 + 1 / ((p : ℝ) - 2))) *
        ∏ p ∈ large, (1 + 1 / ((p : ℝ) - 2)) :=
      (prod_filter_mul_prod_filter_not s (· ≤ 131072) _).symm
    _ ≤ _ := by
      rw [hs]
      change orderSample 131072 k * _ ≤ _
      apply mul_le_mul_of_nonneg_left (hl.trans hExp)
      unfold orderSample
      apply prod_nonneg
      intro p hp
      have hp' : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))

theorem order_sum_of_bounds (growth : lk_order_growth) (sample : lk_order_sample) :
    lk_order_sum := by
  let I := Icc 1 (16384 : ℕ)
  let U := orderSample 131072
  let B : ℝ := 31726406582170 / (10^9 * 16384) +
    259964609693760739 / (10^9 * 16384 * (2228190 - 16384)) +
      12 * (1 + 14 * (694 / 1000)) / 16384
  have hB : B < 1952 / 1000 := by norm_num [B]
  change 10^9 * (∑ k ∈ I, U k) ≤ 31726406582170 ∧
    10^9 * (∑ k ∈ I, (k : ℝ) * U k) ≤ 259964609693760739 at sample
  have hfinite : ∀ s : Finset ℕ, (∑ d ∈ s, orderTerm d) ≤ B := by
    intro s
    refine (cesaro_le 16384 growth (by decide) s).trans ?_
    change (∑ k ∈ I, localMass (2 ^ k - 1)) / (16384 : ℝ) +
      12 * (1 + Real.log (16384 : ℝ)) / 16384 ≤ B
    have hL := sum_le_sum (s := I) fun k hk =>
      sample_missing_bound k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    change (∑ k ∈ I, localMass (2 ^ k - 1)) ≤
      ∑ k ∈ I, U k * (1 + (k : ℝ) / (2228190 - 16384)) at hL
    have he (k : ℕ) : U k * (1 + (k : ℝ) / (2228190 - 16384)) =
        U k + (k : ℝ) * U k / (2228190 - 16384) := by ring
    simp only [he, sum_add_distrib, ← Finset.sum_div] at hL
    have hlog : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
      rw [show (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog]
    dsimp only [B]
    apply add_le_add
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 16384)).mpr
      norm_num at sample hL ⊢
      linarith [sample.1, sample.2]
    · linarith [log_two_upper]
  exact ⟨summable_of_sum_le orderTerm_nonneg hfinite,
    (Real.tsum_le_of_sum_le orderTerm_nonneg hfinite).trans_lt hB⟩

end
end Goldbach.Linnik
