import GRHCharacterSum
import Goldbach.Linnik5SelbergAuxBasic

/-!
# 5S · the Λ² upper bound with one prime in progressions (GRH)

For real `ξ` with `ξ₁ = 1`, the square `(Σ_{d ∈ D, d ∣ k+h} ξ_d)²` is one when `k + h` is a
prime `> z`. Expanding it gives `Σ_{d₁,d₂ ∈ D} ξ_{d₁} ξ_{d₂} ψ(N-h; [d₁,d₂], -h)`. Every
`l = [d₁,d₂]` is coprime to `h` and at most `z² ≤ N`, so the class `-h ≡ (l-1)h mod l` is
reduced, and `GRHTransfer.vonMangoldt_progression_bound` costs `(9K₀+3) √N log² N` per pair.
-/

namespace Goldbach.Linnik5Sel

open Finset Linnik Linnik5
open scoped Classical

noncomputable section

/-- Only `d = 1` of the support divides a prime `p > z`. -/
lemma divisor_sum_prime {h z p : ℕ} {ξ : ℕ → ℝ} (hz : 1 ≤ z) (hp : p.Prime) (hzp : z < p)
    (hξ1 : ξ 1 = 1) :
    ∑ d ∈ sieveSupport h z, (if d ∣ p then ξ d else 0) = 1 := by
  rw [sum_eq_single 1]
  · rw [if_pos (one_dvd p), hξ1]
  · intro d hd hd1
    rw [if_neg]
    intro hdp
    rcases (Nat.dvd_prime hp).mp hdp with h1 | h2
    · exact hd1 h1
    · have := le_of_mem hd
      omega
  · intro h1
    exact absurd (one_mem_support hz) h1

/-- The pointwise Λ² majorant of the sifted pair sum. -/
lemma sifted_le_majorant {N h z : ℕ} {ξ : ℕ → ℝ} (hz : 1 ≤ z) (hξ1 : ξ 1 = 1) :
    siftedPairs N h z ≤ ∑ k ∈ Icc 1 (N - h), ArithmeticFunction.vonMangoldt k *
      (∑ d ∈ sieveSupport h z, if d ∣ k + h then ξ d else 0) ^ 2 := by
  unfold siftedPairs
  rw [sum_filter]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hP
  · rw [divisor_sum_prime hz hP.1 hP.2 hξ1]
    simp
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

/-- Expanding the square: `[d₁ ∣ m][d₂ ∣ m] = [[d₁,d₂] ∣ m]`. -/
lemma majorant_expand (N h z : ℕ) (ξ : ℕ → ℝ) :
    ∑ k ∈ Icc 1 (N - h), ArithmeticFunction.vonMangoldt k *
      (∑ d ∈ sieveSupport h z, if d ∣ k + h then ξ d else 0) ^ 2 =
    ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z, ξ d₁ * ξ d₂ *
      ∑ k ∈ Icc 1 (N - h),
        (if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) := by
  have h1 : ∀ k ∈ Icc 1 (N - h), ArithmeticFunction.vonMangoldt k *
      (∑ d ∈ sieveSupport h z, if d ∣ k + h then ξ d else 0) ^ 2 =
      ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z, ξ d₁ * ξ d₂ *
        (if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) := by
    intro k _
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d₂ _ => ?_
    by_cases hd₁ : d₁ ∣ k + h
    · by_cases hd₂ : d₂ ∣ k + h
      · rw [if_pos hd₁, if_pos hd₂, if_pos (Nat.lcm_dvd hd₁ hd₂)]
        ring
      · rw [if_pos hd₁, if_neg hd₂,
          if_neg (fun h' => hd₂ ((Nat.dvd_lcm_right d₁ d₂).trans h'))]
        ring
    · rw [if_neg hd₁, if_neg (fun h' => hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h'))]
      ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d₂ _ => ?_
  rw [mul_sum]

lemma one_le_three_sqrt_log_sq {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ 3 * Real.sqrt N * Real.log N ^ 2 := by
  have hl : (0.6931471803 : ℝ) < Real.log N :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hl2 : (0.48 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
  nlinarith

lemma log_two_mul_le {N l u : ℕ} (hN : 2 ≤ N) (hl : 1 ≤ l) (hlN : l ≤ N) (hu : 1 ≤ u)
    (huN : u ≤ N) : Real.log (2 * (l : ℝ) * (u : ℝ)) ≤ 3 * Real.log N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hlNr : (l : ℝ) ≤ N := by exact_mod_cast hlN
  have huNr : (u : ℝ) ≤ N := by exact_mod_cast huN
  have hprod : (2 : ℝ) * l * u ≤ (N : ℝ) ^ 3 := by
    have h1 : (2 : ℝ) * l * u ≤ 2 * N * N := by
      have := mul_le_mul hlNr huNr (by linarith) (by linarith)
      nlinarith
    have h2 : (N : ℝ) * N * 2 ≤ N * N * N := mul_le_mul_of_nonneg_left hNr (by positivity)
    have h3 : (N : ℝ) ^ 3 = N * N * N := by ring
    nlinarith
  calc Real.log (2 * (l : ℝ) * (u : ℝ)) ≤ Real.log ((N : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hprod
    _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num

/-- One prime in the reduced class `-h mod l` under GRH, uniformly in `l ≤ N`. -/
lemma pair_progression (hGRH : DirichletLZerosOnLine) :
    ∃ B : ℝ, 0 < B ∧ ∀ N h l : ℕ, 2 ≤ N → h < N → 1 ≤ l → l ≤ N → Nat.Coprime l h →
      |(∑ k ∈ Icc 1 (N - h), if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) -
        ((N - h : ℕ) : ℝ) / (l.totient : ℝ)| ≤ B * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound hGRH
  refine ⟨9 * K + 3, by positivity, ?_⟩
  intro N h l hN hhN hl hlN hcop
  have : NeZero l := ⟨by omega⟩
  have hbase := one_le_three_sqrt_log_sq hN
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hφ : (1 : ℝ) ≤ (l.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hah : (l - 1) * h + h = l * h := by
    have h1 : l - 1 + 1 = l := Nat.sub_add_cancel hl
    calc (l - 1) * h + h = (l - 1 + 1) * h := by ring
      _ = l * h := by rw [h1]
  have hclass : ∀ k, (l ∣ k + h ↔ k ≡ (l - 1) * h [MOD l]) := by
    intro k
    have hlh : l * h ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right l h)
    constructor
    · intro hdvd
      apply Nat.ModEq.add_right_cancel' h
      rw [hah]
      exact (Nat.modEq_zero_iff_dvd.mpr hdvd).trans hlh.symm
    · intro hmod
      have h1 := Nat.ModEq.add_right h hmod
      rw [hah] at h1
      exact Nat.modEq_zero_iff_dvd.mp (h1.trans hlh)
  have hcop' : Nat.Coprime ((l - 1) * h) l :=
    Nat.Coprime.mul_left ((Nat.coprime_self_sub_left hl).mpr (Nat.coprime_one_left l)) hcop.symm
  rcases Nat.lt_or_ge (N - h) 2 with hu | hu
  · have hu1 : N - h = 1 := by omega
    have hzero : (∑ k ∈ Icc 1 (N - h),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) = 0 := by
      rw [hu1]
      simp
    rw [hzero, zero_sub, abs_neg, hu1, Nat.cast_one, abs_of_nonneg (by positivity)]
    calc (1 : ℝ) / l.totient ≤ 1 := by rw [div_le_one (by linarith)]; exact hφ
      _ ≤ 3 * Real.sqrt N * Real.log N ^ 2 := hbase
      _ ≤ (9 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
  · have hP := hprog l ((l - 1) * h) hcop' ((N - h : ℕ) : ℝ) (by exact_mod_cast hu)
    rw [Nat.floor_natCast, sum_filter] at hP
    have hsum : (∑ k ∈ Icc 1 (N - h),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) =
        ∑ k ∈ Icc 1 (N - h),
          if k ≡ (l - 1) * h [MOD l] then ArithmeticFunction.vonMangoldt k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : l ∣ k + h
      · rw [if_pos hk, if_pos ((hclass k).mp hk)]
      · rw [if_neg hk, if_neg (fun h' => hk ((hclass k).mpr h'))]
    rw [hsum]
    refine hP.trans ?_
    have hsy : Real.sqrt ((N - h : ℕ) : ℝ) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N h)
    have hl3 := log_two_mul_le hN hl hlN (by omega : 1 ≤ N - h) (Nat.sub_le N h)
    have hl0 : 0 ≤ Real.log (2 * (l : ℝ) * ((N - h : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have : (1 : ℝ) ≤ ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - h)
      nlinarith
    have hl2 : Real.log (2 * (l : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2 ≤ 9 * Real.log N ^ 2 := by
      nlinarith
    calc K * Real.sqrt ((N - h : ℕ) : ℝ) * Real.log (2 * (l : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2
        ≤ K * Real.sqrt N * (9 * Real.log N ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsy hK.le) hl2 (sq_nonneg _)
          positivity
      _ ≤ (9 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith

end

end Goldbach.Linnik5Sel

namespace Goldbach

open Finset Linnik Linnik5

/-- 5S · the Λ² upper bound with one prime in progressions under GRH. -/
theorem lk5_sieve_upper_of : lk5_sieve_upper := by
  intro hGRH
  obtain ⟨B, hB, hpair⟩ := Linnik5Sel.pair_progression hGRH
  refine ⟨B, hB, ?_⟩
  intro N h z ξ hh hhN hz hzN hξ1 _ hξabs
  have hN : 2 ≤ N := by omega
  have hE : 0 ≤ B * Real.sqrt N * Real.log N ^ 2 := by
    have := Real.log_natCast_nonneg N
    positivity
  have hterm : ∀ d₁ ∈ sieveSupport h z, ∀ d₂ ∈ sieveSupport h z,
      ξ d₁ * ξ d₂ * (∑ k ∈ Icc 1 (N - h),
        if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) ≤
      ((N - h : ℕ) : ℝ) * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        B * Real.sqrt N * Real.log N ^ 2 := by
    intro d₁ hd₁ d₂ hd₂
    have hp₁ := Linnik5Sel.pos_of_mem hd₁
    have hp₂ := Linnik5Sel.pos_of_mem hd₂
    have hl1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp₁.ne' hp₂.ne')
    have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
    have hlN : Nat.lcm d₁ d₂ ≤ N := by
      have h1 : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hp₁ hp₂) hdvd
      have h2 : d₁ * d₂ ≤ z * z :=
        Nat.mul_le_mul (Linnik5Sel.le_of_mem hd₁) (Linnik5Sel.le_of_mem hd₂)
      exact h1.trans (h2.trans (by rw [← sq]; exact hzN))
    have hcop : Nat.Coprime (Nat.lcm d₁ d₂) h :=
      Nat.Coprime.coprime_dvd_left hdvd
        (Nat.Coprime.mul_left (Linnik5Sel.coprime_of_mem hd₁) (Linnik5Sel.coprime_of_mem hd₂))
    have hP := hpair N h (Nat.lcm d₁ d₂) hN hhN hl1 hlN hcop
    have hξξ : |ξ d₁ * ξ d₂| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hξabs d₁) (abs_nonneg _) (hξabs d₂)
    set A := ∑ k ∈ Icc 1 (N - h),
      if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0 with hA
    have hsplit : ξ d₁ * ξ d₂ * A =
        ((N - h : ℕ) : ℝ) * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        ξ d₁ * ξ d₂ * (A - ((N - h : ℕ) : ℝ) / ((Nat.lcm d₁ d₂).totient : ℝ)) := by
      ring
    have herr : ξ d₁ * ξ d₂ * (A - ((N - h : ℕ) : ℝ) / ((Nat.lcm d₁ d₂).totient : ℝ)) ≤
        B * Real.sqrt N * Real.log N ^ 2 := by
      calc _ ≤ |ξ d₁ * ξ d₂ * (A - ((N - h : ℕ) : ℝ) / ((Nat.lcm d₁ d₂).totient : ℝ))| :=
            le_abs_self _
        _ = |ξ d₁ * ξ d₂| * |A - ((N - h : ℕ) : ℝ) / ((Nat.lcm d₁ d₂).totient : ℝ)| :=
            abs_mul _ _
        _ ≤ 1 * (B * Real.sqrt N * Real.log N ^ 2) :=
            mul_le_mul hξξ hP (abs_nonneg _) zero_le_one
        _ = B * Real.sqrt N * Real.log N ^ 2 := one_mul _
    rw [hsplit]
    linarith
  have hcard : ((sieveSupport h z).card : ℝ) ≤ z := by
    exact_mod_cast Linnik5Sel.card_support_le h z
  have hcard0 : (0 : ℝ) ≤ (sieveSupport h z).card := Nat.cast_nonneg _
  calc siftedPairs N h z
      ≤ ∑ k ∈ Icc 1 (N - h), ArithmeticFunction.vonMangoldt k *
          (∑ d ∈ sieveSupport h z, if d ∣ k + h then ξ d else 0) ^ 2 :=
        Linnik5Sel.sifted_le_majorant hz hξ1
    _ = ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z, ξ d₁ * ξ d₂ *
          ∑ k ∈ Icc 1 (N - h),
            (if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) :=
        Linnik5Sel.majorant_expand N h z ξ
    _ ≤ ∑ d₁ ∈ sieveSupport h z, ∑ d₂ ∈ sieveSupport h z,
          (((N - h : ℕ) : ℝ) * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
            B * Real.sqrt N * Real.log N ^ 2) :=
        sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    _ = ((N - h : ℕ) : ℝ) * selbergForm h z ξ +
          ((sieveSupport h z).card : ℝ) * (((sieveSupport h z).card : ℝ) *
            (B * Real.sqrt N * Real.log N ^ 2)) := by
        unfold selbergForm
        simp_rw [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ((N - h : ℕ) : ℝ) * selbergForm h z ξ +
          (z : ℝ) * ((z : ℝ) * (B * Real.sqrt N * Real.log N ^ 2)) := by
        gcongr
    _ = ((N - h : ℕ) : ℝ) * selbergForm h z ξ +
          B * (z : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by ring

end Goldbach
