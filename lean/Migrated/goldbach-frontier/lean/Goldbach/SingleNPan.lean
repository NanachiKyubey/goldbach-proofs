import Mathlib

/-!
# Goldbach.SingleNPan: Pan's identity at one Goldbach target (algebra of Proposition A)

Mathlib only.  With `Λ(m) = -∑_{d ∣ m} μ(d) log d` and the split of the divisor pairs
`dk = m < N` according to `k ≤ K` or `k > K` (an integer cutoff `K`):

* `rN N = ∑_{m < N} Λ(m) Λ(N - m)`;
* `panT K N = 𝒯_K(N) = ∑_{k ≤ K} ∑_{kj < N} μ(j) log j · Λ(N - kj)`;
* `panS K N = S₁^K(N) = -∑_{dk < N, k > K} μ(d) log d · Λ(N - dk)`;

and `rN_eq_panS_sub_panT : rN N = panS K N - panT K N` holds exactly.  The inner long-`k` sum
is a prime sum over the progression `n ≡ N (mod d)`, `1 ≤ n ≤ N - d (K + 1)`
(`inner_eq_progression`), which is the form the GRH estimate in `Goldbach.SingleNPanGRH` uses.
-/

namespace Goldbach.SingleN

open Finset

/-- `r(N) = ∑_{m < N} Λ(m) Λ(N - m)` (ordered, with prime powers). -/
noncomputable def rN (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (N - 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N - m)

/-- Pan's short sum `𝒯_K(N) = ∑_{k ≤ K} ∑_{kj < N} μ(j) log j · Λ(N - kj)`. -/
noncomputable def panT (K N : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 K, ∑ j ∈ Icc 1 ((N - 1) / k),
    (ArithmeticFunction.moebius j : ℝ) * Real.log j * ArithmeticFunction.vonMangoldt (N - k * j)

/-- The long sum `S₁^K(N) = -∑_{dk < N, k > K} μ(d) log d · Λ(N - dk)`. -/
noncomputable def panS (K N : ℕ) : ℝ :=
  -∑ d ∈ Icc 1 (N - 1), (ArithmeticFunction.moebius d : ℝ) * Real.log d *
    ∑ k ∈ Ioc K ((N - 1) / d), ArithmeticFunction.vonMangoldt (N - d * k)

/-- Pan's identity `Λ(m) = -∑_{d ∣ m} μ(d) log d`. -/
theorem vonMangoldt_eq_neg_sum (m : ℕ) :
    ArithmeticFunction.vonMangoldt m =
      -∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log d := by
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := m)
  simp only [ArithmeticFunction.log_apply] at h
  linarith

/-- Divisor sums over `m ≤ M` as sums over pairs `dk ≤ M`. -/
theorem sum_divisors_swap {β : Type*} [AddCommMonoid β] (M : ℕ) (F : ℕ → ℕ → β) :
    ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, F d (m / d) =
      ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), F d k := by
  rw [Finset.sum_comm' (t' := Icc 1 M) (s' := fun d => (Icc 1 M).filter (fun m => d ∣ m))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have himg : (Icc 1 M).filter (fun m => d ∣ m) = (Icc 1 (M / d)).image (fun k => d * k) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp at hm1
          · exact h
        · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hmM
      · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm] at hkM
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hkM⟩,
          dvd_mul_right d k⟩
    rw [himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.mul_div_cancel_left k (by omega)]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left (by omega) hxy
  · intro m d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hm1, hmM⟩, hdm, hm0⟩
      exact ⟨⟨⟨hm1, hmM⟩, hdm⟩, Nat.pos_of_dvd_of_pos hdm (by omega),
        (Nat.le_of_dvd (by omega) hdm).trans hmM⟩
    · rintro ⟨⟨⟨hm1, hmM⟩, hdm⟩, hd1, hdM⟩
      exact ⟨⟨hm1, hmM⟩, hdm, by omega⟩

/-- The two orders of summation over the pairs `dk ≤ M`. -/
theorem sum_hyperbola_swap (M : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), G d k =
      ∑ k ∈ Icc 1 M, ∑ d ∈ Icc 1 (M / k), G d k := by
  apply Finset.sum_comm'
  intro d k
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hdM⟩, hk1, hkM⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at hkM
    have hkk : k ≤ k * d := Nat.le_mul_of_pos_right k (by omega)
    refine ⟨⟨hd1, ?_⟩, hk1, by omega⟩
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hkM
  · rintro ⟨⟨hd1, hdM⟩, hk1, hkM⟩
    rw [Nat.le_div_iff_mul_le (by omega)] at hdM
    have hdd : d ≤ d * k := Nat.le_mul_of_pos_right d (by omega)
    refine ⟨⟨hd1, by omega⟩, hk1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hdM

/-- **Pan's decomposition** `r(N) = S₁^K(N) - 𝒯_K(N)`, exactly, for every integer cutoff `K`. -/
theorem rN_eq_panS_sub_panT (K N : ℕ) : rN N = panS K N - panT K N := by
  set M := N - 1 with hM
  set G : ℕ → ℕ → ℝ := fun d k => (ArithmeticFunction.moebius d : ℝ) * Real.log d *
    ArithmeticFunction.vonMangoldt (N - d * k) with hG
  -- Pan's identity inside `r(N)`
  have h1 : rN N = -∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, G d (m / d) := by
    unfold rN
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [vonMangoldt_eq_neg_sum m, neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [hG]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [sum_divisors_swap M G] at h1
  -- split each inner sum at `k = K`
  have hsplit : ∀ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), G d k =
      ∑ k ∈ Icc 1 (M / d), (if k ≤ K then G d k else 0) + ∑ k ∈ Ioc K (M / d), G d k := by
    intro d _
    generalize M / d = L
    conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 L) (fun k => k ≤ K)]
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le]
    omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at h1
  -- the short part is `𝒯_K(N)`
  have hT : ∑ d ∈ Icc 1 M, ∑ k ∈ Icc 1 (M / d), (if k ≤ K then G d k else 0) = panT K N := by
    rw [sum_hyperbola_swap M (fun d k => if k ≤ K then G d k else 0)]
    have hpull : ∀ k ∈ Icc 1 M, ∑ d ∈ Icc 1 (M / k), (if k ≤ K then G d k else 0) =
        if k ≤ K then ∑ d ∈ Icc 1 (M / k), G d k else 0 := by
      intro k _
      by_cases h : k ≤ K <;> simp [h]
    rw [Finset.sum_congr rfl hpull, ← Finset.sum_filter]
    have hsub : ∑ k ∈ (Icc 1 M).filter (fun k => k ≤ K), ∑ d ∈ Icc 1 (M / k), G d k =
        ∑ k ∈ Icc 1 K, ∑ d ∈ Icc 1 (M / k), G d k := by
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        omega
      · intro k hk hnot
        have hk' := Finset.mem_Icc.mp hk
        have hkM : M < k := by
          by_contra h
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩, hk'.2⟩)
        rw [Nat.div_eq_of_lt hkM]
        simp
    rw [hsub]
    unfold panT
    rw [← hM]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hG]
    rw [mul_comm j k]
  -- the long part is `-S₁^K(N)`
  have hS : ∑ d ∈ Icc 1 M, ∑ k ∈ Ioc K (M / d), G d k = -panS K N := by
    unfold panS
    rw [neg_neg, ← hM]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hG, Finset.mul_sum]
  rw [h1, hT, hS]
  ring

/-- For `d ≥ 1`, the long-`k` inner sum is the prime sum over the progression
`n ≡ N (mod d)`, `1 ≤ n ≤ N - d (K + 1)`. -/
theorem inner_eq_progression (K N d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Ioc K ((N - 1) / d), ArithmeticFunction.vonMangoldt (N - d * k) =
      ∑ n ∈ (Icc 1 (N - d * (K + 1))).filter (fun n => n ≡ N [MOD d]),
        ArithmeticFunction.vonMangoldt n := by
  apply Finset.sum_nbij' (fun k => N - d * k) (fun n => (N - n) / d)
  · intro k hk
    simp only [Finset.mem_Ioc] at hk
    have h1 : k * d ≤ N - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
    have h2 : d * (K + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
    have h0 : 0 < d * k := Nat.mul_pos (by omega) (by omega)
    rw [mul_comm] at h1
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h3 : N - d * k + d * k = N := by omega
    show (N - d * k) % d = N % d
    conv_rhs => rw [← h3]
    rw [Nat.add_mul_mod_self_left]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hmod⟩ := hn
    have hle : n ≤ N := le_trans hnN (Nat.sub_le _ _)
    have hdvd : d ∣ N - n := (Nat.modEq_iff_dvd' hle).mp hmod
    obtain ⟨q, hq⟩ := hdvd
    simp only [Finset.mem_Ioc]
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
    have hq1 : d * (K + 1) ≤ d * q := by omega
    have hq2 : d * q ≤ N - 1 := by omega
    refine ⟨?_, ?_⟩
    · have := Nat.le_of_mul_le_mul_left hq1 (by omega)
      omega
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hq2
  · intro k hk
    simp only [Finset.mem_Ioc] at hk
    have h1 : k * d ≤ N - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hk.2
    rw [mul_comm] at h1
    show (N - (N - d * k)) / d = k
    rw [Nat.sub_sub_self (by omega), Nat.mul_div_cancel_left k (by omega)]
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hmod⟩ := hn
    have hle : n ≤ N := le_trans hnN (Nat.sub_le _ _)
    have hdvd : d ∣ N - n := (Nat.modEq_iff_dvd' hle).mp hmod
    show N - d * ((N - n) / d) = n
    rw [Nat.mul_div_cancel' hdvd]
    omega
  · intro k _
    rfl

/-- `S₁^K(N)` as a Möbius-weighted sum of prime sums over progressions. -/
theorem panS_eq_progression (K N : ℕ) :
    panS K N = -∑ d ∈ Icc 1 (N - 1), (ArithmeticFunction.moebius d : ℝ) * Real.log d *
      ∑ n ∈ (Icc 1 (N - d * (K + 1))).filter (fun n => n ≡ N [MOD d]),
        ArithmeticFunction.vonMangoldt n := by
  unfold panS
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [inner_eq_progression K N d (Finset.mem_Icc.mp hd).1]

end Goldbach.SingleN
