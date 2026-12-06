import Goldbach.SieveRange4MeanAuxError

/-! The square deductions vanish in the limit. -/

namespace Goldbach.SieveRange4Mean

open Finset Filter
open SieveRangeMean (phi_eq_one_iff)
open scoped Classical Topology

noncomputable section

lemma tendsto_log_div_pow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℕ => Real.log (x X) / x X ^ r) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

lemma sum_inv_sq_Icc_le {Z K : ℕ} (hZ : 1 ≤ Z) :
    (∑ q ∈ Icc Z K, ((q : ℝ) ^ 2)⁻¹) ≤ 2 / Z := by
  have hset : Icc Z K = Ioo (Z - 1) (K + 1) := by
    ext q
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hset]
  have h := sum_Ioo_inv_sq_le (α := ℝ) (Z - 1) (K + 1)
  have hc : ((Z - 1 : ℕ) : ℝ) + 1 = Z := by
    rw [Nat.cast_sub hZ]
    ring
  rwa [hc] at h

lemma squares_le {X : ℕ} (hX : 16 ≤ X) :
    (Real.log (x X) / (x X / 4)) *
      ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (squareCount n : ℝ) ≤
      Real.log (x X) * (2 / x X ^ sr4Theta + 8 / x X ^ (1 / 2 : ℝ)) := by
  set Z := sr2Z X sr4Theta with hZdef
  have hx16 : (16 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hx0 : 0 < x X := by linarith
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hZ1 : 1 ≤ Z := z_pos (by omega)
  have hZx : x X ^ sr4Theta ≤ (Z : ℝ) := z_ge X
  have hxt : 0 < x X ^ sr4Theta := Real.rpow_pos_of_pos hx0 _
  let Qsq : ℕ → Prop := fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d
  let S := (Icc 1 (X / 2)).filter Qsq
  set K := Nat.sqrt (X / 2) with hK
  -- step 1: drop the cell condition
  have h1 : ∑ n ∈ srI X, srPhi Z n * (squareCount n : ℝ) ≤
      ∑ n ∈ srI X, srPhi Z n * ∑ d ∈ n.divisors.filter Qsq, (1 : ℝ) := by
    refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (phi_nonneg _ _)
    rw [sum_const, nsmul_eq_mul, mul_one]
    unfold squareCount
    have hsub : (n.divisors.filter fun d => d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧
        2 * (sr4Cell n d.sqrt + 1) ≤ 572) ⊆ n.divisors.filter Qsq := by
      intro d hd
      obtain ⟨h1, h2, h3, -⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h1, h2, h3⟩
    exact_mod_cast card_le_card hsub
  -- step 2: swap
  rw [divisor_swap X Qsq (fun _ => (1 : ℝ))] at h1
  -- step 3: count bound and reindexing by the square root
  have h3 : ∑ d ∈ S, (1 : ℝ) * (srPhi Z d * rc X d) ≤
      ∑ q ∈ Icc Z K, (x X / 4 * ((q : ℝ) ^ 2)⁻¹ + 1) := by
    calc ∑ d ∈ S, (1 : ℝ) * (srPhi Z d * rc X d)
        ≤ ∑ d ∈ S.filter (fun d => srPhi Z d = 1), (x X / 4 * ((d.sqrt : ℝ) ^ 2)⁻¹ + 1) := by
          rw [Finset.sum_filter (fun d => srPhi Z d = 1)]
          refine sum_le_sum fun d hd => ?_
          have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
          have hsq : d.sqrt ^ 2 = d := (mem_filter.mp hd).2.2
          have hdr : ((d.sqrt : ℝ) ^ 2) = d := by exact_mod_cast hsq
          rw [one_mul]
          by_cases hphi : srPhi Z d = 1
          · rw [if_pos hphi, hphi, one_mul, hdr]
            refine (rc_le X d hd0).trans (le_of_eq ?_)
            field_simp
          · rw [if_neg hphi, phi_eq_zero_of_ne hphi, zero_mul]
      _ = ∑ q ∈ (S.filter (fun d => srPhi Z d = 1)).image Nat.sqrt,
            (x X / 4 * ((q : ℝ) ^ 2)⁻¹ + 1) := by
          rw [sum_image]
          intro d₁ h₁ d₂ h₂ he
          have hs₁ := (mem_filter.mp (mem_filter.mp h₁).1).2.2
          have hs₂ := (mem_filter.mp (mem_filter.mp h₂).1).2.2
          rw [← hs₁, ← hs₂, he]
      _ ≤ ∑ q ∈ Icc Z K, (x X / 4 * ((q : ℝ) ^ 2)⁻¹ + 1) := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro q hq
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
          obtain ⟨hdS, hphi⟩ := mem_filter.mp hd
          obtain ⟨hdI, hp, hsq⟩ := mem_filter.mp hdS
          have hd0 : 0 < d := (mem_Icc.mp hdI).1
          refine mem_Icc.mpr ⟨?_, Nat.sqrt_le_sqrt (mem_Icc.mp hdI).2⟩
          apply rough_prime_ge hphi
          refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hd0.ne'⟩
          exact Dvd.intro _ (by rw [← pow_two]; exact hsq)
  have h4 : ∑ q ∈ Icc Z K, (x X / 4 * ((q : ℝ) ^ 2)⁻¹ + 1) ≤
      x X / 4 * (2 / Z) + (K + 1) := by
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le hZ1) (by positivity)
    · have : ((K + 1 - Z : ℕ) : ℝ) ≤ K + 1 := by
        have : K + 1 - Z ≤ K + 1 := Nat.sub_le _ _
        exact_mod_cast this
      exact this
  have hKx : (K : ℝ) ≤ Real.sqrt (x X) := by
    refine (Nat.cast_le.mpr (Nat.sqrt_le_sqrt (Nat.div_le_self X 2))).trans ?_
    exact Real.nat_sqrt_le_real_sqrt
  have hfac : 0 ≤ Real.log (x X) / (x X / 4) := by positivity
  calc (Real.log (x X) / (x X / 4)) * ∑ n ∈ srI X, srPhi Z n * (squareCount n : ℝ)
      ≤ (Real.log (x X) / (x X / 4)) * (x X / 4 * (2 / Z) + (K + 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h3.trans h4)) hfac
    _ = Real.log (x X) * (2 / Z + 4 * (K + 1) / x X) := by
        field_simp
    _ ≤ Real.log (x X) * (2 / x X ^ sr4Theta + 8 / x X ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hlog
        apply add_le_add
        · exact div_le_div_of_nonneg_left (by norm_num) hxt hZx
        · rw [← Real.sqrt_eq_rpow]
          have hs : 0 < Real.sqrt (x X) := Real.sqrt_pos.mpr hx0
          have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0.le
          have hs1 : 1 ≤ Real.sqrt (x X) := Real.one_le_sqrt.mpr (by linarith)
          rw [div_le_div_iff₀ hx0 hs]
          nlinarith

lemma squares_tendsto :
    Tendsto (fun X : ℕ => (Real.log (x X) / (x X / 4)) *
      ∑ n ∈ srI X, srPhi (sr2Z X sr4Theta) n * (squareCount n : ℝ)) atTop (𝓝 0) := by
  have h1 := tendsto_log_div_pow (show (0 : ℝ) < sr4Theta by norm_num [sr4Theta])
  have h2 := tendsto_log_div_pow (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlim : Tendsto (fun X : ℕ => 2 * (Real.log (x X) / x X ^ sr4Theta) +
      8 * (Real.log (x X) / x X ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).add (h2.const_mul 8)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have : 0 ≤ Real.log (x X) / (x X / 4) := by
      have := Real.log_natCast_nonneg X
      have : 0 ≤ x X := Nat.cast_nonneg X
      positivity
    exact mul_nonneg this (sum_nonneg fun n _ => mul_nonneg (phi_nonneg _ _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop 16] with X hX
    refine (squares_le hX).trans (le_of_eq ?_)
    ring

end
end Goldbach.SieveRange4Mean
