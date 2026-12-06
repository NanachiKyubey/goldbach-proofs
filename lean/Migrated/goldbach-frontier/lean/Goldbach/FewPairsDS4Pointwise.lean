import Goldbach.DoubleSieve4Gap

/-! The physical DS4 comparison with the contribution of true prime pairs retained. -/

namespace Goldbach.FewPairsDS4

open Finset DoubleSieve4Gap
open SieveRangeGap (log_X_le_L)
open scoped Classical

/-- Even integers below the ordered prime-pair threshold used in the DS4 gap. -/
def fewPairs (n : ℕ) : Prop :=
  Even n ∧ (primePairs n : ℝ) < (1 / 768000 : ℝ) * (n : ℝ) / Real.log n ^ 2

noncomputable section

/-- Targets satisfying a predicate on the lower quarter of the dyadic interval. -/
def quarter (Q : ℕ → Prop) (X : ℕ) : Finset ℕ := (Ioc X (X + X / 4)).filter Q

lemma quarter_subset {Q : ℕ → Prop} {X : ℕ} : quarter Q X ⊆ Icc X (Y X) := by
  intro n hn
  have ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨hlo.le, by unfold Y; omega⟩

lemma weighted_pairs_lt {X n : ℕ} {c : ℝ} (hX : 3 ≤ X) (hn : X ≤ n)
    (h : (primePairs n : ℝ) < c * (n : ℝ) / Real.log n ^ 2) :
    Real.log (x X) ^ 2 * (primePairs n : ℝ) < c * (n : ℝ) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hle : Real.log (x X) ≤ Real.log (n : ℝ) := by
    unfold x
    exact Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hn)
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hle 2
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans_lt ?_
  simpa only [mul_comm] using (lt_div_iff₀ (pow_pos hlog 2)).mp h

/-- On the lower quarter the prime-prime terms contribute at most `log(X)^2 * primePairs n`. -/
theorem pointwise_of (τm τp : DSTable) (hSm : ds4SignsMinus τm) (hSp : ds4SignsPlus τp)
    (hRb : ds4_R_basic) (hτm : ds4TableOK τm) :
    sr2Eventually fun X => ∀ n ∈ Ioc X (X + X / 4),
      (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((ds4R τm X j : ℝ) : ℂ)) (dsWC (ds4W τp true) X) (Y X) n).re ≤
        8000 * Real.sqrt (x X) * L X ^ 3 + Real.log (x X) ^ 2 * (primePairs n : ℝ) := by
  obtain ⟨Xm, hXm, hm⟩ := hSm
  obtain ⟨Xp, _, hp⟩ := hSp
  obtain ⟨Xr, _, hr⟩ := hRb τm hτm
  refine ⟨max Xm (max Xp Xr), hXm.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hn
  have hmX := hm X (by omega)
  have hpX := hp X (by omega)
  have hrX := hr X (by omega)
  set ℓ := Real.log (x X) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg X
  let S := (Icc 1 (Y X)).filter (fun j => j < n ∧ n - j ≤ Y X)
  let pairTerm (j : ℕ) : ℝ := if j.Prime ∧ (n - j).Prime then ℓ ^ 2 else 0
  have hpair0 (j : ℕ) : 0 ≤ pairTerm j := by
    unfold pairTerm
    split_ifs <;> positivity
  have hterm : ∀ j ∈ S, ds4W τm false X j * ArithmeticFunction.vonMangoldt (n - j) -
      ds4R τm X j * ds4W τp true X (n - j) ≤ 2000 * ℓ * Exc.npL (n - j) + pairTerm j := by
    intro j _
    dsimp only [pairTerm]
    have hR0 : 0 ≤ ds4R τm X j := add_nonneg (hrX j).1 (hrX j).2.1
    have hR1 : ds4R τm X j ≤ 2000 * ℓ := (hrX j).2.2.1
    have hWp0 := (hpX (n - j)).2.1
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt (n - j) :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hnp0 := Exc.npL_nonneg (n - j)
    by_cases hjI : j ∈ dsIv false X
    · have hjI' := mem_Ioc.mp (show j ∈ Ioc (X / 4) (X / 2) by rwa [dsIv_false] at hjI)
      have hk' : n - j ∈ Ioc (X / 2) X := mem_Ioc.mpr ⟨by omega, by omega⟩
      have hk : n - j ∈ dsIv true X := by rwa [dsIv_true]
      have hΛlog (hq : (n - j).Prime) : ArithmeticFunction.vonMangoldt (n - j) ≤ ℓ := by
        rw [ArithmeticFunction.vonMangoldt_apply_prime hq, hℓ]
        have hkle := (mem_Ioc.mp hk').2
        exact Real.log_le_log (by exact_mod_cast (show 0 < n - j by omega))
          (by unfold x; exact_mod_cast hkle)
      by_cases hjp : j.Prime
      · rw [(hmX j).2.2.1 hjI hjp]
        by_cases hq : (n - j).Prime
        · rw [if_pos ⟨hjp, hq⟩, pow_two]
          linarith only [mul_le_mul_of_nonneg_left (hΛlog hq) hℓ0,
            mul_nonneg hR0 hWp0, mul_nonneg (by positivity : 0 ≤ 2000 * ℓ) hnp0]
        · rw [if_neg (fun h => hq h.2), ← Exc.npL_of_not_prime hq, add_zero]
          nlinarith only [mul_nonneg hR0 hWp0, mul_nonneg hℓ0 hnp0]
      · rw [if_neg (fun h => hjp h.1), add_zero]
        have hWR := (hmX j).2.2.2.1 hjp
        have hΛ : ArithmeticFunction.vonMangoldt (n - j) ≤
            ds4W τp true X (n - j) + Exc.npL (n - j) := by
          by_cases hq : (n - j).Prime
          · rw [(hpX (n - j)).2.2.2.1 hk hq]
            exact (hΛlog hq).trans (le_add_of_nonneg_right hnp0)
          · rw [← Exc.npL_of_not_prime hq]
            exact le_add_of_nonneg_left hWp0
        have h1 := mul_le_mul_of_nonneg_right hWR hΛ0
        have h2 := mul_le_mul_of_nonneg_left hΛ hR0
        have h3 := mul_le_mul_of_nonneg_right hR1 hnp0
        nlinarith only [h1, h2, h3]
    · rw [(hmX j).1 hjI, zero_mul, zero_sub]
      exact (neg_nonpos.mpr (mul_nonneg hR0 hWp0)).trans (add_nonneg (by positivity) (hpair0 j))
  have hnp : (∑ j ∈ S, Exc.npL (n - j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    have hinj : Set.InjOn (fun j => n - j) (S : Set ℕ) := by
      intro u hu v hv heq
      have hu' := (mem_filter.mp (show u ∈ S from hu)).2.1
      have hv' := (mem_filter.mp (show v ∈ S from hv)).2.1
      dsimp only at heq
      omega
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Exc.npL_nonneg k)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn, htop⟩ := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  have hpair : (∑ j ∈ S, pairTerm j) ≤ ℓ ^ 2 * (primePairs n : ℝ) := calc
    _ ≤ ∑ j ∈ Icc 1 n, pairTerm j := sum_le_sum_of_subset_of_nonneg (fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2.1.le⟩)
      (fun j _ _ => hpair0 j)
    _ = _ := by unfold pairTerm; rw [← sum_filter, sum_const, nsmul_eq_mul, primePairs, mul_comm]
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by
    rw [PowerSavingGap.cast_Y, L]
    linarith
  have hL1 := PowerSavingGap.one_le_L X
  have hsq : 0 ≤ Real.sqrt (x X) := Real.sqrt_nonneg _
  have htail : 2000 * ℓ * (∑ j ∈ S, Exc.npL (n - j)) ≤ 8000 * Real.sqrt (x X) * L X ^ 3 := calc
    _ ≤ 2000 * ℓ * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) :=
      mul_le_mul_of_nonneg_left (hnp.trans (Exc.sum_npL_le (by unfold Y; omega))) (by positivity)
    _ ≤ 2000 * L X * (2 * (2 * Real.sqrt (x X)) * L X) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (log_X_le_L hX₀) (by norm_num)) ?_
        (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = 8000 * Real.sqrt (x X) * L X ^ 2 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (L X)]
  have hsum : (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
      (addCount (fun j => ((ds4R τm X j : ℝ) : ℂ)) (dsWC (ds4W τp true) X) (Y X) n).re =
      ∑ j ∈ S, (ds4W τm false X j * ArithmeticFunction.vonMangoldt (n - j) -
        ds4R τm X j * ds4W τp true X (n - j)) := by
    unfold addCount
    rw [Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [dsWC, vM, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add htail hpair

end

end Goldbach.FewPairsDS4
