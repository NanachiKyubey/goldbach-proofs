import Goldbach.LinnikSeriesAuxTail

/-!
# Module G, part 5: proof of the series tail (12)
-/

namespace Goldbach.LkG

open Finset Filter Goldbach.Linnik
open scoped Classical Topology

noncomputable section

/-- The eventual conditions on `N` used in the tail. -/
lemma tail_eventually (hc : lk_cutoff) {k : ℕ} (hk : 1 ≤ k) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M ≤ ell N ∧ k * 2 ^ ell N < N ∧ Real.log N ≤ ell N := by
  have E1 : ∀ᶠ N : ℕ in atTop, M ≤ ell N := by
    filter_upwards [hc.1.eventually_ge_atTop ⌈M⌉₊] with N hN
    exact (Nat.le_ceil M).trans (by exact_mod_cast hN)
  have E2 : ∀ᶠ N : ℕ in atTop, k * 2 ^ ell N < N := by
    have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hc.2.2.1, hlog.eventually_ge_atTop (k : ℝ), eventually_ge_atTop 1]
      with N h2 hlogN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hL1 : (1 : ℝ) ≤ Real.log N := hkR.trans hlogN
    have hLpos : 0 < 16 * Real.log N ^ 2 := by nlinarith
    have hL16 : (k : ℝ) < 16 * Real.log N ^ 2 := by
      nlinarith [mul_le_mul hL1 hlogN (by norm_num) (by linarith)]
    have : (k : ℝ) * 2 ^ ell N < N := by
      calc (k : ℝ) * 2 ^ ell N ≤ k * (N / (16 * Real.log N ^ 2)) := by gcongr
        _ = k * N / (16 * Real.log N ^ 2) := by ring
        _ < N := by
            rw [div_lt_iff₀ hLpos]
            nlinarith
    exact_mod_cast this
  have E3 : ∀ᶠ N : ℕ in atTop, Real.log N ≤ ell N := by
    have hlt : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    filter_upwards [hc.2.1.eventually (gt_mem_nhds hlt), hc.1.eventually_ge_atTop 1] with N h h1
    have : (0 : ℝ) < ell N := by exact_mod_cast h1
    rw [div_lt_one this] at h
    exact h.le
  filter_upwards [E1, E2, E3] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The series tail (12) for the actual, varying targets. -/
theorem series_tail_main (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk_series_tail := by
  intro D hD k hk ε hε
  obtain ⟨C, hC, hCb⟩ := ha.2.1
  obtain ⟨j, hj⟩ := exists_nat_gt (8 * C / ε)
  have hj0 : 0 < j := by
    have : (0 : ℝ) < 8 * C / ε := by positivity
    exact_mod_cast this.trans hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * 6 ^ (6 ^ j + 1) / ε + 1 := ⟨_, rfl⟩
  have hK0 : 0 ≤ 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  filter_upwards [tail_eventually hc hk (1 + 8 * C * (1 + Real.log K) / ε)] with N hN _hEven
  obtain ⟨h1, h2, h3⟩ := hN
  dsimp only
  set l := ell N with hl
  have hM0 : 0 ≤ 8 * C * (1 + Real.log K) / ε := by positivity
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hlR : (0 : ℝ) < l := by linarith
  have hl0 : 0 < l := by exact_mod_cast hlR
  have hN0 : 0 < N := by
    have : 0 < k * 2 ^ l := by positivity
    omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (N : ℝ) ^ ((j : ℝ)⁻¹) := ⟨_, rfl⟩
  have hNj : 1 ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := Real.one_le_rpow hNR (by positivity)
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 < B := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Icc 1 ⌊B⌋₊).filter (fun d => d ∉ D) := ⟨_, rfl⟩
  have hpos : ∀ t : Fin k → Fin l, powSum t < N := fun t => (powSum_le t).trans_lt h2
  have hn0 : ∀ t : Fin k → Fin l, N - powSum t ≠ 0 := fun t => by
    have := hpos t
    omega
  obtain ⟨R, hR⟩ : ∃ R : (Fin k → Fin l) → ℝ, ∀ t, R t =
      ∑ d ∈ (N - powSum t).divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), hWeight d :=
    ⟨_, fun _ => rfl⟩
  have hR0 : ∀ t, 0 ≤ R t := fun t => by
    rw [hR]
    exact sum_nonneg fun d _ => hW_nonneg d
  have hR1 : ∀ t, R t ≤ ε / 4 := by
    intro t
    rw [hR]
    calc ∑ d ∈ (N - powSum t).divisors.filter (fun d : ℕ => d ∉ D ∧ B < (d : ℝ)), hWeight d
        ≤ ∑ d ∈ (N - powSum t).divisors.filter (fun d : ℕ => B < (d : ℝ)), hWeight d := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            simp only [mem_filter] at hd ⊢
            exact ⟨hd.1, hd.2.2⟩
          · intro d _ _
            exact hW_nonneg d
      _ ≤ 6 ^ (6 ^ j + 1) * (N : ℝ) ^ ((j : ℝ)⁻¹) / B :=
          rankin_tail (hn0 t) (Nat.sub_le _ _) hj0 hB0
      _ ≤ ε / 4 := by
          rw [div_le_iff₀ hB0, hB]
          have hKe : (6 : ℝ) ^ (6 ^ j + 1) ≤ ε / 4 * K := by
            have e : 4 * (6 : ℝ) ^ (6 ^ j + 1) / ε * ε = 4 * 6 ^ (6 ^ j + 1) := by
              field_simp
            rw [hK]
            nlinarith
          have hNj0 : (0 : ℝ) ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) := by linarith
          nlinarith
  have hind : ∀ (t : Fin k → Fin l) (d : ℕ), (d ∣ N - powSum t) ↔ N ≡ powSum t [MOD d] := by
    intro t d
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (hpos t).le]
  have hsplit : ∀ t : Fin k → Fin l, localMass (N - powSum t) =
      ∑ d ∈ D, hWeight d * (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) +
      ∑ d ∈ S, hWeight d * (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) + R t := by
    intro t
    rw [localMass_split (hn0 t) D hB0.le, hR t, hS]
    simp only [hind t, mul_ite, mul_one, mul_zero]
  have hlk : (0 : ℝ) < (l : ℝ) ^ k := by positivity
  have hrp : ∀ d, residueProb l k d N * (l : ℝ) ^ k =
      ∑ t : Fin k → Fin l, (if N ≡ powSum t [MOD d] then (1 : ℝ) else 0) := by
    intro d
    unfold residueProb
    rw [div_mul_cancel₀ _ hlk.ne', sum_boole]
  have hmean : meanSeries N k * (l : ℝ) ^ k =
      (∑ d ∈ D, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      (∑ d ∈ S, hWeight d * residueProb l k d N) * (l : ℝ) ^ k +
      ∑ t : Fin k → Fin l, R t := by
    unfold meanSeries tuples
    rw [← hl, div_mul_cancel₀ _ hlk.ne']
    rw [sum_congr rfl (fun t _ => hsplit t), sum_add_distrib, sum_add_distrib]
    rw [sum_mul, sum_mul]
    congr 2
    · rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_assoc, hrp, mul_sum]
    · rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_assoc, hrp, mul_sum]
  have hrem : meanSeries N k - ∑ d ∈ D, hWeight d * residueProb l k d N =
      ∑ d ∈ S, hWeight d * residueProb l k d N + (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k := by
    have e : (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k =
        meanSeries N k - ∑ d ∈ D, hWeight d * residueProb l k d N -
          ∑ d ∈ S, hWeight d * residueProb l k d N := by
      rw [div_eq_iff hlk.ne']
      linear_combination -hmean
    rw [e]
    ring
  rw [hrem]
  have hA'0 : 0 ≤ ∑ d ∈ S, hWeight d * residueProb l k d N :=
    sum_nonneg fun d _ => mul_nonneg (hW_nonneg d) (residueProb_nonneg _ _ _ _)
  have hRs : (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k ≤ ε / 4 := by
    rw [div_le_iff₀ hlk]
    calc ∑ t : Fin k → Fin l, R t ≤ ∑ _t : Fin k → Fin l, ε / 4 := sum_le_sum fun t _ => hR1 t
      _ = ε / 4 * (l : ℝ) ^ k := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_fin]
          push_cast
          ring
  have hRs0 : 0 ≤ (∑ t : Fin k → Fin l, R t) / (l : ℝ) ^ k :=
    div_nonneg (sum_nonneg fun t _ => hR0 t) hlk.le
  have hA'1 : ∑ d ∈ S, hWeight d * residueProb l k d N ≤
      ∑ d ∈ S, orderTerm d + (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d _
    by_cases he : eligible d
    · have := residueProb_le_inv he hl0 hk N
      unfold orderTerm
      calc hWeight d * residueProb l k d N ≤ hWeight d * (1 / ord d + 1 / l) :=
            mul_le_mul_of_nonneg_left this (hW_nonneg d)
        _ = hWeight d / ord d + 1 / l * hWeight d := by ring
    · unfold orderTerm
      rw [hW_of_not he]
      simp
  have hord : ∑ d ∈ S, orderTerm d ≤ sigma - ∑ d ∈ D, orderTerm d := by
    have hdisj : Disjoint S D := by
      rw [disjoint_left]
      intro d hd hdD
      rw [hS] at hd
      exact (mem_filter.mp hd).2 hdD
    have := hs.1.sum_le_tsum (S ∪ D) (fun d _ => orderTerm_nonneg d)
    rw [sum_union hdisj] at this
    unfold sigma
    linarith
  have hfloor1 : 1 ≤ ⌊B⌋₊ := Nat.le_floor (by exact_mod_cast hB1)
  have hhS : ∑ d ∈ S, hWeight d ≤ C * (1 + Real.log B) := by
    calc ∑ d ∈ S, hWeight d ≤ ∑ d ∈ Icc 1 ⌊B⌋₊, hWeight d := by
          rw [hS]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hW_nonneg d)
      _ ≤ C * (1 + Real.log ⌊B⌋₊) := hCb _ hfloor1
      _ ≤ C * (1 + Real.log B) := by
          have hf0 : (0 : ℝ) < ⌊B⌋₊ := by exact_mod_cast hfloor1
          gcongr
          exact Nat.floor_le hB0.le
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogB : Real.log B = Real.log K + (j : ℝ)⁻¹ * Real.log N := by
    rw [hB, Real.log_mul (by linarith) (by linarith), Real.log_rpow hNpos]
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hfinal : (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d ≤ ε / 4 := by
    have hCj : C / j ≤ ε / 8 := by
      rw [div_le_iff₀ hjR]
      have := hj
      rw [div_lt_iff₀ hε] at this
      linarith
    have hCj0 : 0 ≤ C / j := by positivity
    have hLN : Real.log N / l ≤ 1 := by
      rw [div_le_one hlR]
      exact h3
    have hfirst : C * (1 + Real.log K) / l ≤ ε / 8 := by
      rw [div_le_iff₀ hlR]
      have : 8 * C * (1 + Real.log K) / ε ≤ l := by linarith
      rw [div_le_iff₀ hε] at this
      linarith
    calc (1 / (l : ℝ)) * ∑ d ∈ S, hWeight d ≤ (1 / (l : ℝ)) * (C * (1 + Real.log B)) := by
          gcongr
      _ = C * (1 + Real.log K) / l + C / j * (Real.log N / l) := by
          rw [hlogB]
          field_simp
          ring
      _ ≤ ε / 8 + ε / 8 * 1 := by
          gcongr
      _ = ε / 4 := by ring
  constructor
  · linarith
  · linarith

end

end Goldbach.LkG
