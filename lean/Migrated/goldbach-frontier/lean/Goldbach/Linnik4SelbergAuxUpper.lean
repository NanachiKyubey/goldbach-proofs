import Goldbach.Linnik4Defs
import Goldbach.Linnik5SelbergAuxUpper

/-!
# 4S · the class-restricted Λ² upper bound with one prime in progressions (GRH)

Port of `Linnik5SelbergAuxUpper` with the extra condition `k ≡ r (mod 3)`, `r ∈ {1, 2}`, on the
weighted variable `k` and the sifting support `sieveSupport (3h) z` (odd squarefree `d ≤ z`
coprime to `3h`).

For real `ξ` with `ξ₁ = 1`, the square `(Σ_{d ∈ D, d ∣ k+h} ξ_d)²` is one when `k + h` is a prime
`> z`. Expanding it gives `Σ_{d₁,d₂ ∈ D} ξ_{d₁} ξ_{d₂} A₃(l)` with `l = [d₁,d₂]` and
`A₃(l) = Σ_{k ≤ N-h, k ≡ r (3), l ∣ k+h} Λ(k)`. Every `l` is coprime to `3h`, so the two
congruences `k ≡ r (3)`, `k ≡ -h (l)` form one reduced class modulo `3l` (the Chinese remainder
theorem), `3l ≤ 3z² ≤ 3N`, and `GRHTransfer.vonMangoldt_progression_bound` gives
`A₃(l) = (N-h)/(2 φ(l)) + O(√N log² N)`, because `φ(3l) = 2 φ(l)`.
-/

namespace Goldbach.Linnik4Sel

open Finset Linnik Linnik5 Linnik4
open scoped Classical

noncomputable section

/-- `Σ_{1 ≤ k ≤ N-h, k ≡ r (3), k+h prime, z < k+h} Λ(k)`: the von Mangoldt weight sits on the
smaller element of the class `r`; the larger one is sifted by the primes up to `z`. -/
def siftedPairs3 (N h r z : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r ∧ (k + h).Prime ∧ z < k + h),
    ArithmeticFunction.vonMangoldt k

/-- The pointwise Λ² majorant of the class-restricted sifted pair sum. -/
lemma sifted3_le_majorant {N h r z : ℕ} {ξ : ℕ → ℝ} (hz : 1 ≤ z) (hξ1 : ξ 1 = 1) :
    siftedPairs3 N h r z ≤ ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
      ArithmeticFunction.vonMangoldt k *
        (∑ d ∈ sieveSupport (3 * h) z, if d ∣ k + h then ξ d else 0) ^ 2 := by
  unfold siftedPairs3
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k % 3 = r
  · by_cases hP : (k + h).Prime ∧ z < k + h
    · rw [if_pos ⟨hk, hP⟩, if_pos hk,
        Linnik5Sel.divisor_sum_prime (h := 3 * h) hz hP.1 hP.2 hξ1]
      simp
    · rw [if_neg (fun hh => hP ⟨hh.2.1, hh.2.2⟩), if_pos hk]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  · rw [if_neg (fun hh => hk hh.1), if_neg hk]

/-- Expanding the square: `[d₁ ∣ m][d₂ ∣ m] = [[d₁,d₂] ∣ m]`, for any finite set of weighted
variables `k ∈ S` with weights `w`. -/
lemma expand_general (S s : Finset ℕ) (w ξ : ℕ → ℝ) (c : ℕ) :
    ∑ k ∈ S, w k * (∑ d ∈ s, if d ∣ k + c then ξ d else 0) ^ 2 =
    ∑ d₁ ∈ s, ∑ d₂ ∈ s, ξ d₁ * ξ d₂ *
      ∑ k ∈ S, (if Nat.lcm d₁ d₂ ∣ k + c then w k else 0) := by
  have h1 : ∀ k ∈ S, w k * (∑ d ∈ s, if d ∣ k + c then ξ d else 0) ^ 2 =
      ∑ d₁ ∈ s, ∑ d₂ ∈ s, ξ d₁ * ξ d₂ *
        (if Nat.lcm d₁ d₂ ∣ k + c then w k else 0) := by
    intro k _
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d₂ _ => ?_
    by_cases hd₁ : d₁ ∣ k + c
    · by_cases hd₂ : d₂ ∣ k + c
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

/-- `l ∣ k + h` is the class `k ≡ (l-1) h (mod l)`. -/
lemma dvd_add_iff_modEq {l : ℕ} (h : ℕ) (hl : 1 ≤ l) (k : ℕ) :
    l ∣ k + h ↔ k ≡ (l - 1) * h [MOD l] := by
  have hah : (l - 1) * h + h = l * h := by
    have h1 : l - 1 + 1 = l := Nat.sub_add_cancel hl
    calc (l - 1) * h + h = (l - 1 + 1) * h := by ring
      _ = l * h := by rw [h1]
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

/-- The two conditions `k ≡ r (3)` and `l ∣ k + h` form one reduced class modulo `3 l`
(Chinese remainder theorem), for `l` coprime to `3h` and `r ∈ {1, 2}`. -/
lemma class_exists {l h r : ℕ} (hl : 1 ≤ l) (hcoph : Nat.Coprime l h) (hcop3 : Nat.Coprime l 3)
    (hr : r = 1 ∨ r = 2) :
    ∃ c : ℕ, Nat.Coprime c (l * 3) ∧ ∀ k : ℕ, (k % 3 = r ∧ l ∣ k + h) ↔ k ≡ c [MOD l * 3] := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop3 ((l - 1) * h) r
  have hcl : Nat.Coprime c l := by
    have hcop' : Nat.Coprime ((l - 1) * h) l :=
      Nat.Coprime.mul_left ((Nat.coprime_self_sub_left hl).mpr (Nat.coprime_one_left l))
        hcoph.symm
    have := hc1.gcd_eq
    unfold Nat.Coprime at hcop' ⊢
    rw [this]
    exact hcop'
  have hc3 : Nat.Coprime c 3 := by
    have := hc2.gcd_eq
    unfold Nat.Coprime
    rw [this]
    rcases hr with rfl | rfl <;> decide
  refine ⟨c, Nat.Coprime.mul_right hcl hc3, fun k => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop3]
  constructor
  · rintro ⟨hk3, hkl⟩
    refine ⟨((dvd_add_iff_modEq h hl k).mp hkl).trans hc1.symm, ?_⟩
    have hkr : k ≡ r [MOD 3] := by
      unfold Nat.ModEq
      rw [hk3]
      rcases hr with rfl | rfl <;> rfl
    exact hkr.trans hc2.symm
  · rintro ⟨hkl, hk3⟩
    refine ⟨?_, (dvd_add_iff_modEq h hl k).mpr (hkl.trans hc1)⟩
    have hkr := hk3.trans hc2
    unfold Nat.ModEq at hkr
    rcases hr with rfl | rfl <;> omega

lemma log_mul_three_le {N l u : ℕ} (hN : 3 ≤ N) (hl : 1 ≤ l) (hlN : l ≤ N) (hu : 1 ≤ u)
    (huN : u ≤ N) : Real.log (2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ)) ≤ 4 * Real.log N := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hlNr : (l : ℝ) ≤ N := by exact_mod_cast hlN
  have huNr : (u : ℝ) ≤ N := by exact_mod_cast huN
  have hprod : 2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ) ≤ (N : ℝ) ^ 4 := by
    push_cast
    have h1 : (l : ℝ) * u ≤ N * N := mul_le_mul hlNr huNr (by linarith) (by linarith)
    have h2 : (6 : ℝ) ≤ N * N := by nlinarith
    have h3 : 0 ≤ (l : ℝ) * u := by positivity
    have h4 := mul_nonneg (sub_nonneg.mpr h2) h3
    have h5 := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (by linarith : (0 : ℝ) ≤ N)
      (by linarith : (0 : ℝ) ≤ N))
    nlinarith
  calc Real.log (2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ)) ≤ Real.log ((N : ℝ) ^ 4) :=
        Real.log_le_log (by positivity) hprod
    _ = 4 * Real.log N := by rw [Real.log_pow]; norm_num

/-- One prime in the reduced class `k ≡ r (3)`, `k ≡ -h (l)` under GRH, uniformly in `l ≤ N`:
the density is `1/φ(3l) = 1/(2 φ(l))`. -/
lemma pair_progression3 (hGRH : DirichletLZerosOnLine) :
    ∃ B : ℝ, 0 < B ∧ ∀ N h l r : ℕ, 3 ≤ N → h < N → 1 ≤ l → l ≤ N → Nat.Coprime l h →
      Nat.Coprime l 3 → (r = 1 ∨ r = 2) →
      |(∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
          if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) -
        ((N - h : ℕ) : ℝ) / (2 * (l.totient : ℝ))| ≤ B * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound hGRH
  refine ⟨16 * K + 3, by positivity, ?_⟩
  intro N h l r hN hhN hl hlN hcoph hcop3 hr
  have hN2 : 2 ≤ N := by omega
  have : NeZero (l * 3) := ⟨by omega⟩
  have hbase := Linnik5Sel.one_le_three_sqrt_log_sq hN2
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hφ : (1 : ℝ) ≤ (l.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  obtain ⟨c, hcc, hclass⟩ := class_exists hl hcoph hcop3 hr
  have hφ3 : (((l * 3).totient : ℕ) : ℝ) = 2 * (l.totient : ℝ) := by
    rw [Nat.totient_mul hcop3, Nat.totient_prime Nat.prime_three]
    push_cast
    ring
  rcases Nat.lt_or_ge (N - h) 2 with hu | hu
  · have hu1 : N - h = 1 := by omega
    have hzero : (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk1 : k = 1 := by
        have := mem_Icc.mp (mem_filter.mp hk).1
        omega
      subst hk1
      simp
    rw [hzero, zero_sub, abs_neg, hu1, Nat.cast_one, abs_of_nonneg (by positivity)]
    calc (1 : ℝ) / (2 * l.totient) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ 3 * Real.sqrt N * Real.log N ^ 2 := hbase
      _ ≤ (16 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
  · have hP := hprog (l * 3) c hcc ((N - h : ℕ) : ℝ) (by exact_mod_cast hu)
    rw [Nat.floor_natCast, sum_filter, hφ3] at hP
    have hsum : (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) =
        ∑ k ∈ Icc 1 (N - h), if k ≡ c [MOD l * 3] then ArithmeticFunction.vonMangoldt k else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≡ c [MOD l * 3]
      · obtain ⟨h1, h2⟩ := (hclass k).mpr hk
        rw [if_pos hk, if_pos h1, if_pos h2]
      · rw [if_neg hk]
        by_cases h1 : k % 3 = r
        · rw [if_pos h1, if_neg (fun h2 => hk ((hclass k).mp ⟨h1, h2⟩))]
        · rw [if_neg h1]
    rw [hsum]
    refine hP.trans ?_
    have hsy : Real.sqrt ((N - h : ℕ) : ℝ) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N h)
    have hl3 := log_mul_three_le hN hl hlN (by omega : 1 ≤ N - h) (Nat.sub_le N h)
    have hl0 : 0 ≤ Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ ((l * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l * 3)
      have h2 : (1 : ℝ) ≤ ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - h)
      nlinarith
    have hl2 : Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2 ≤
        16 * Real.log N ^ 2 := by
      have := pow_le_pow_left₀ hl0 hl3 2
      nlinarith
    calc K * Real.sqrt ((N - h : ℕ) : ℝ) *
          Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2
        ≤ K * Real.sqrt N * (16 * Real.log N ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsy hK.le) hl2 (sq_nonneg _)
          positivity
      _ ≤ (16 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith

/-- Primes `p ≡ r (3)` with `p + h` prime and `p ≤ y` are at most `y`; the others have
`Λ(p) = log p ≥ log y` and appear in the class-restricted sifted sum. -/
lemma jtPairs3_mul_log_le (N h r z : ℕ) {y : ℝ} (hy : 1 < y) (hzy : (z : ℝ) ≤ y) :
    (jtPairs3 N h r : ℝ) * Real.log y ≤ y * Real.log y + siftedPairs3 N h r z := by
  have hly : 0 < Real.log y := Real.log_pos hy
  unfold jtPairs3
  set P := (Icc 1 N).filter
    (fun p => p % 3 = r ∧ p.Prime ∧ (p + h).Prime ∧ p + h ≤ N) with hP
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ y)
  have hsmall : ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hpP).1).1
      exact mem_Icc.mpr ⟨hp1, Nat.le_floor hpy⟩
    calc ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ ((Icc 1 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hlarge : ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      siftedPairs3 N h r z := by
    calc ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y
        = ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), ArithmeticFunction.vonMangoldt p := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
          have hpr : p.Prime := (mem_filter.mp hpP).2.2.1
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          exact Real.log_le_log (by linarith) (le_of_lt (not_le.mp hpy))
      _ ≤ siftedPairs3 N h r z := by
          unfold siftedPairs3
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
            obtain ⟨hpI, hp3, _, hph, hphN⟩ := mem_filter.mp hpP
            have hp1 := (mem_Icc.mp hpI).1
            have hzp : (z : ℝ) < p := lt_of_le_of_lt hzy (not_le.mp hpy)
            have hzp' : z < p := by exact_mod_cast hzp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, by omega⟩, hp3, hph, by omega⟩
          · intro k _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  have hcard : (P.card : ℝ) = ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hcard, add_mul]
  have := mul_le_mul_of_nonneg_right hsmall hly.le
  linarith

/-- 4S · the Λ² upper bound in the class `r (mod 3)` with one prime in progressions under GRH. -/
theorem sieve_upper3_of (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N h r z : ℕ) (ξ : ℕ → ℝ),
      0 < h → h < N → 3 ≤ N → (r = 1 ∨ r = 2) → 1 ≤ z → z ^ 2 ≤ N → ξ 1 = 1 →
      (∀ d, ξ d ≠ 0 → d ∈ sieveSupport (3 * h) z) → (∀ d, |ξ d| ≤ 1) →
      siftedPairs3 N h r z ≤ ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
        K * (z : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨B, hB, hpair⟩ := pair_progression3 hGRH
  refine ⟨B, hB, ?_⟩
  intro N h r z ξ hh hhN hN hr hz hzN hξ1 _ hξabs
  have hE : 0 ≤ B * Real.sqrt N * Real.log N ^ 2 := by
    have := Real.log_natCast_nonneg N
    positivity
  have hterm : ∀ d₁ ∈ sieveSupport (3 * h) z, ∀ d₂ ∈ sieveSupport (3 * h) z,
      ξ d₁ * ξ d₂ * (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) ≤
      ((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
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
    have hcop : Nat.Coprime (Nat.lcm d₁ d₂) (3 * h) :=
      Nat.Coprime.coprime_dvd_left hdvd
        (Nat.Coprime.mul_left (Linnik5Sel.coprime_of_mem hd₁) (Linnik5Sel.coprime_of_mem hd₂))
    have hcoph : Nat.Coprime (Nat.lcm d₁ d₂) h := hcop.coprime_mul_left_right
    have hcop3 : Nat.Coprime (Nat.lcm d₁ d₂) 3 := hcop.coprime_mul_right_right
    have hP := hpair N h (Nat.lcm d₁ d₂) r hN hhN hl1 hlN hcoph hcop3 hr
    have hξξ : |ξ d₁ * ξ d₂| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hξabs d₁) (abs_nonneg _) (hξabs d₂)
    set A := ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
      if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0 with hA
    have hsplit : ξ d₁ * ξ d₂ * A =
        ((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        ξ d₁ * ξ d₂ * (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))) := by
      ring
    have herr : ξ d₁ * ξ d₂ *
        (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))) ≤
        B * Real.sqrt N * Real.log N ^ 2 := by
      calc _ ≤ |ξ d₁ * ξ d₂ *
            (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ)))| := le_abs_self _
        _ = |ξ d₁ * ξ d₂| *
            |A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))| := abs_mul _ _
        _ ≤ 1 * (B * Real.sqrt N * Real.log N ^ 2) :=
            mul_le_mul hξξ hP (abs_nonneg _) zero_le_one
        _ = B * Real.sqrt N * Real.log N ^ 2 := one_mul _
    rw [hsplit]
    linarith
  have hcard : ((sieveSupport (3 * h) z).card : ℝ) ≤ z := by
    exact_mod_cast Linnik5Sel.card_support_le (3 * h) z
  have hcard0 : (0 : ℝ) ≤ (sieveSupport (3 * h) z).card := Nat.cast_nonneg _
  calc siftedPairs3 N h r z
      ≤ ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r), ArithmeticFunction.vonMangoldt k *
          (∑ d ∈ sieveSupport (3 * h) z, if d ∣ k + h then ξ d else 0) ^ 2 :=
        sifted3_le_majorant hz hξ1
    _ = ∑ d₁ ∈ sieveSupport (3 * h) z, ∑ d₂ ∈ sieveSupport (3 * h) z, ξ d₁ * ξ d₂ *
          ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
            (if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) :=
        expand_general _ _ _ _ _
    _ ≤ ∑ d₁ ∈ sieveSupport (3 * h) z, ∑ d₂ ∈ sieveSupport (3 * h) z,
          (((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
            B * Real.sqrt N * Real.log N ^ 2) :=
        sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    _ = ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          ((sieveSupport (3 * h) z).card : ℝ) * (((sieveSupport (3 * h) z).card : ℝ) *
            (B * Real.sqrt N * Real.log N ^ 2)) := by
        unfold selbergForm
        simp_rw [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          (z : ℝ) * ((z : ℝ) * (B * Real.sqrt N * Real.log N ^ 2)) := by
        gcongr
    _ = ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          B * (z : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by ring

end

end Goldbach.Linnik4Sel
