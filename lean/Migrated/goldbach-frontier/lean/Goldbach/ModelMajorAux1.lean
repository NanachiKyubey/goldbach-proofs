import Goldbach.Defs

/-!
# Goldbach.ModelMajorAux1: totient lower bound, size of the model weights, identity (K1)

Mathlib-only.  Deliverables of this file:

* `Goldbach.totientLowerBound : TotientLowerBound`  (`q^(3/4) ≤ 2 φ(q)`),
* `Goldbach.modelWeightBound : ModelWeightBound`    (`|w_d| ≤ 8 Q0^(1/4)`),
* `Goldbach.modelWeight_key`                         (identity (K1) of the blueprint).

Auxiliary public lemmas live in the namespace `Goldbach.ModelMajor`.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace ModelMajor

/-! ## Reindexing the multiples of `d` in `[1, N]` -/

/-- The multiples of `d` in `[1, N]` are `d * k`, `k ∈ [1, N / d]`. -/
theorem filter_dvd_Icc_eq_image (d N : ℕ) (hd : 0 < d) :
    (Icc 1 N).filter (fun m => d ∣ m) = (Icc 1 (N / d)).image (fun k => d * k) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp at h1
      · exact hk
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h2)
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hk1, le_trans (Nat.mul_le_mul_left d hk2) (Nat.mul_div_le N d)⟩,
      dvd_mul_right d k⟩

theorem injOn_mul_left (d : ℕ) (hd : 0 < d) (s : Set ℕ) : Set.InjOn (fun k => d * k) s :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

/-- A sum over the multiples of `d` in `[1, N]`. -/
theorem sum_filter_dvd_Icc {M : Type*} [AddCommMonoid M] (d N : ℕ) (hd : 0 < d) (f : ℕ → M) :
    ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), f m = ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  rw [filter_dvd_Icc_eq_image d N hd]
  exact sum_image (injOn_mul_left d hd _)

/-- The number of multiples of `d` in `[1, N]`. -/
theorem card_filter_dvd_Icc (d N : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
  rw [filter_dvd_Icc_eq_image d N hd, card_image_of_injOn (injOn_mul_left d hd _)]
  simp

end ModelMajor

open ModelMajor

/-! ## The totient lower bound -/

private lemma cube_le_pred_pow_four {p : ℕ} (hp : 5 ≤ p) : p ^ 3 ≤ (p - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 5 := ⟨p - 5, by omega⟩
  have h : m + 5 - 1 = m + 4 := by omega
  rw [h]
  calc (m + 5) ^ 3 ≤ (m + 5) ^ 3 + (m ^ 4 + 15 * m ^ 3 + 81 * m ^ 2 + 181 * m + 131) :=
        Nat.le_add_right _ _
    _ = (m + 4) ^ 4 := by ring

/-- For `m` coprime to `6`, `m^3 ≤ φ(m)^4`. -/
private lemma cube_le_totient_pow_four_of_coprime_six :
    ∀ m : ℕ, ¬ 2 ∣ m → ¬ 3 ∣ m → m ^ 3 ≤ Nat.totient m ^ 4 := by
  intro m
  induction m using Nat.recOnPrimePow with
  | zero => intro h2 _; exact absurd (dvd_zero 2) h2
  | one => intro _ _; simp
  | prime_pow_mul a p n hp hpa hn ih =>
    intro h2 h3
    have ha2 : ¬ 2 ∣ a := fun h => h2 (dvd_mul_of_dvd_right h _)
    have ha3 : ¬ 3 ∣ a := fun h => h3 (dvd_mul_of_dvd_right h _)
    have hppn : p ∣ p ^ n * a := dvd_mul_of_dvd_left (dvd_pow_self p hn.ne') a
    have hp2 : p ≠ 2 := by rintro rfl; exact h2 hppn
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hppn
    have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
    have hp5 : 5 ≤ p := by
      have h2' := hp.two_le
      omega
    have hcop : Nat.Coprime (p ^ n) a :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp]
    have h1 := ih ha2 ha3
    have h5 := cube_le_pred_pow_four hp5
    have hpk : (p ^ (k + 1)) ^ 3 ≤ (p ^ k) ^ 4 * p ^ 3 := by
      have e : (p ^ (k + 1)) ^ 3 = (p ^ k) ^ 3 * p ^ 3 := by ring
      rw [e]
      exact Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (pow_pos hp.pos k) (by norm_num))
    calc (p ^ (k + 1) * a) ^ 3 = (p ^ (k + 1)) ^ 3 * a ^ 3 := by ring
      _ ≤ ((p ^ k) ^ 4 * p ^ 3) * a ^ 3 := Nat.mul_le_mul_right _ hpk
      _ ≤ ((p ^ k) ^ 4 * (p - 1) ^ 4) * Nat.totient a ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) h1
      _ = (p ^ k * (p - 1) * Nat.totient a) ^ 4 := by ring

private lemma totient_two_pow (a : ℕ) : (2 ^ a) ^ 3 ≤ 8 * Nat.totient (2 ^ a) ^ 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    have h : (2 ^ k) ^ 3 ≤ (2 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e]
    calc (2 ^ (k + 1)) ^ 3 = 8 * (2 ^ k) ^ 3 := by ring
      _ ≤ 8 * (2 ^ k) ^ 4 := Nat.mul_le_mul_left 8 h
      _ = 8 * (2 ^ k * 1) ^ 4 := by ring

private lemma totient_three_pow (b : ℕ) :
    16 * (3 ^ b) ^ 3 ≤ 27 * Nat.totient (3 ^ b) ^ 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_three]
    have h : (3 ^ k) ^ 3 ≤ (3 ^ k) ^ 4 :=
      Nat.pow_le_pow_right (pow_pos (by norm_num) k) (by norm_num)
    have e : (3 : ℕ) - 1 = 2 := rfl
    rw [e]
    calc 16 * (3 ^ (k + 1)) ^ 3 = 432 * (3 ^ k) ^ 3 := by ring
      _ ≤ 432 * (3 ^ k) ^ 4 := Nat.mul_le_mul_left 432 h
      _ = 27 * (3 ^ k * 2) ^ 4 := by ring

/-- `q^3 ≤ 16 φ(q)^4` for every `q ≥ 1`. -/
private lemma cube_le_totient_pow_four (q : ℕ) (hq : 1 ≤ q) :
    q ^ 3 ≤ 16 * Nat.totient q ^ 4 := by
  obtain ⟨a, q1, hq1, rfl⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ≠ 0) 2 (by norm_num)
  have hq1' : q1 ≠ 0 := by
    rintro rfl
    simp at hq
  obtain ⟨b, m, hm3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq1' 3 (by norm_num)
  have hm2 : ¬ 2 ∣ m := fun h => hq1 (dvd_mul_of_dvd_right h _)
  have hc2m : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2
  have hc3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
  have hc23 : Nat.Coprime 2 3 := by norm_num
  have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
    Nat.Coprime.pow_left a (Nat.Coprime.mul_right (Nat.Coprime.pow_right b hc23) hc2m)
  have hc2 : Nat.Coprime (3 ^ b) m := Nat.Coprime.pow_left b hc3m
  rw [Nat.totient_mul hc1, Nat.totient_mul hc2]
  have h2 := totient_two_pow a
  have h3 := totient_three_pow b
  have hm := cube_le_totient_pow_four_of_coprime_six m hm2 hm3
  have key : 16 * (2 ^ a * (3 ^ b * m)) ^ 3 ≤
      216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by
    calc 16 * (2 ^ a * (3 ^ b * m)) ^ 3
        = (2 ^ a) ^ 3 * (16 * (3 ^ b) ^ 3) * m ^ 3 := by ring
      _ ≤ (8 * Nat.totient (2 ^ a) ^ 4) * (27 * Nat.totient (3 ^ b) ^ 4) *
            Nat.totient m ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hm
      _ = 216 * (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 := by ring
  generalize (2 ^ a * (3 ^ b * m)) ^ 3 = X at key ⊢
  generalize (Nat.totient (2 ^ a) * (Nat.totient (3 ^ b) * Nat.totient m)) ^ 4 = Y at key ⊢
  omega

/-- I2c: `q^(3/4) ≤ 2 φ(q)` for every `q ≥ 1`. -/
theorem totientLowerBound : TotientLowerBound := by
  intro q hq
  have hnat := cube_le_totient_pow_four q hq
  have hreal : (q : ℝ) ^ 3 ≤ (2 * (Nat.totient q : ℝ)) ^ 4 := by
    have h : ((q ^ 3 : ℕ) : ℝ) ≤ ((16 * Nat.totient q ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at h
    calc (q : ℝ) ^ 3 ≤ 16 * (Nat.totient q : ℝ) ^ 4 := h
      _ = (2 * (Nat.totient q : ℝ)) ^ 4 := by ring
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h34 : ((q : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (q : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0, ← Real.rpow_natCast]
    congr 1
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [h34]
  exact hreal

/-! ## The size of the model weights -/

private lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have e : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [e, Real.rpow_one]

private lemma rpow_quarter_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  norm_num

/-- If `x^4 = y^4 + c` then `4y + c / x^3 ≤ 4x`. -/
private lemma quarter_step (x y c : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4 + c) :
    4 * y + c / x ^ 3 ≤ 4 * x := by
  have h3 : 0 < x ^ 3 := by positivity
  have key : c ≤ 4 * (x - y) * x ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (x - y))
      (by positivity : (0 : ℝ) ≤ 3 * x ^ 2 + 2 * x * y + y ^ 2)]
  have h' : c / x ^ 3 ≤ 4 * (x - y) := by
    rw [div_le_iff₀ h3]
    exact key
  linarith

/-- `∑_{j ≤ J} d / (dj)^(3/4) ≤ 4 (dJ)^(1/4)`. -/
private lemma sum_quarter (d : ℕ) (hd : 0 < d) (J : ℕ) :
    ∑ j ∈ Icc 1 J, (d : ℝ) / ((d * j : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
      4 * ((d * J : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  induction J with
  | zero =>
    rw [Finset.Icc_eq_empty_iff.mpr (by norm_num), Finset.sum_empty]
    positivity
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1)]
    have hpos : (0 : ℝ) < ((d * (J + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hd (Nat.succ_pos J))
    have hx : 0 < ((d * (J + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
    have hy : 0 ≤ ((d * J : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h4 : (((d * (J + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 =
        (((d * J : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 4 + (d : ℝ) := by
      rw [rpow_quarter_pow_four hpos.le, rpow_quarter_pow_four (Nat.cast_nonneg (d * J))]
      push_cast
      ring
    have h3 : ((d * (J + 1) : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
        (((d * (J + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
      (rpow_quarter_pow_three hpos.le).symm
    rw [h3]
    have hstep := quarter_step _ _ _ hx hy h4
    linarith

/-- I2b: `|w_d| ≤ 8 Q0^(1/4)`. -/
theorem modelWeightBound : ModelWeightBound := by
  intro Q0 d _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : modelWeight Q0 0 = 0 := by
      unfold modelWeight
      simp
    rw [h0, abs_zero]
    positivity
  · have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hterm : ∀ r ∈ (Icc 1 Q0).filter (fun r => d ∣ r),
        |((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ)| ≤
          2 / (r : ℝ) ^ (3 / 4 : ℝ) := by
      intro r hr
      have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
      have hφ : (0 : ℝ) < (Nat.totient r : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr1)
      have hr34 : (0 : ℝ) < (r : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr1) _
      have hμ1 : |((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      have hμ2 : |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
      rw [abs_div, abs_mul, abs_of_pos hφ]
      have htot := totientLowerBound r hr1
      calc |((ArithmeticFunction.moebius r : ℤ) : ℝ)| *
              |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| / (Nat.totient r : ℝ)
          ≤ 1 / (Nat.totient r : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_one₀ hμ1 (abs_nonneg _) hμ2) hφ.le
        _ ≤ 2 / (r : ℝ) ^ (3 / 4 : ℝ) := by
            rw [div_le_div_iff₀ hφ hr34]
            linarith
    have habs : |modelWeight Q0 d| ≤
        (d : ℝ) * ∑ r ∈ (Icc 1 Q0).filter (fun r => d ∣ r), 2 / (r : ℝ) ^ (3 / 4 : ℝ) := by
      unfold modelWeight
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)) hd0
    have hsum : ∑ r ∈ (Icc 1 Q0).filter (fun r => d ∣ r), 2 / (r : ℝ) ^ (3 / 4 : ℝ) =
        ∑ j ∈ Icc 1 (Q0 / d), 2 / ((d * j : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
      sum_filter_dvd_Icc d Q0 hd (fun r => 2 / (r : ℝ) ^ (3 / 4 : ℝ))
    have hq := sum_quarter d hd (Q0 / d)
    have hle : ((d * (Q0 / d) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_div_le Q0 d))
        (by norm_num)
    have hre : (d : ℝ) * ∑ j ∈ Icc 1 (Q0 / d), 2 / ((d * j : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
        2 * ∑ j ∈ Icc 1 (Q0 / d), (d : ℝ) / ((d * j : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [hsum, hre] at habs
    linarith

/-! ## Identity (K1) -/

private lemma sum_moebius_div (s : ℕ) :
    ∑ t ∈ s.divisors, ArithmeticFunction.moebius (s / t) = if s = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors s (fun t => ArithmeticFunction.moebius t)]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f s)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

private lemma inner_moebius_sum (Q0 q r : ℕ) (hq : 0 < q) (hr1 : 1 ≤ r) (hrQ : r ≤ Q0) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r), ArithmeticFunction.moebius (r / d) =
      if r = q then 1 else 0 := by
  by_cases hqr : q ∣ r
  · obtain ⟨s, rfl⟩ := hqr
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h
        simp at hr1
      · exact h
    have himg : (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ q * s) =
        s.divisors.image (fun t => q * t) := by
      ext d
      simp only [mem_filter, mem_Icc, mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨-, ⟨t, rfl⟩, hd⟩
        exact ⟨t, ⟨(Nat.mul_dvd_mul_iff_left hq).mp hd, hs.ne'⟩, rfl⟩
      · rintro ⟨t, ⟨hts, -⟩, rfl⟩
        have ht : 0 < t := Nat.pos_of_dvd_of_pos hts hs
        exact ⟨⟨Nat.mul_pos hq ht,
          le_trans (Nat.mul_le_mul_left q (Nat.le_of_dvd hs hts)) hrQ⟩,
          dvd_mul_right q t, mul_dvd_mul_left q hts⟩
    rw [himg, sum_image (injOn_mul_left q hq _)]
    simp only [Nat.mul_div_mul_left _ _ hq]
    rw [sum_moebius_div]
    by_cases hs1 : s = 1
    · subst hs1
      simp
    · have hne : q * s ≠ q := by
        intro h
        apply hs1
        have h' : q * s = q * 1 := by rw [h, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left hq h'
      rw [if_neg hs1, if_neg hne]
  · have hne : r ≠ q := by
      rintro rfl
      exact hqr dvd_rfl
    rw [if_neg hne]
    apply sum_eq_zero
    intro d hd
    exact absurd (dvd_trans (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2) hqr

/-- Identity (K1): for `q ≥ 1`,
`∑_{d ≤ Q0, q ∣ d} w_d / d = μ(q)/φ(q)` if `q ≤ Q0`, and `0` otherwise. -/
theorem modelWeight_key (Q0 q : ℕ) (hq : 0 < q) :
    ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) =
      if q ≤ Q0 then ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)
      else 0 := by
  have h1 : ∀ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) =
      ∑ r ∈ (Icc 1 Q0).filter (fun r => d ∣ r),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold modelWeight
    rw [mul_div_cancel_left₀ _ hd0]
  have h2 : ∀ r ∈ Icc 1 Q0, ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ) =
      if r = q then ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)
      else 0 := by
    intro r hr
    obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hr
    have hint := inner_moebius_sum Q0 q r hq hr1 hrQ
    have hcast : ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
        ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) = if r = q then 1 else 0 := by
      rw [← Int.cast_sum, hint]
      split_ifs <;> simp
    calc ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) / (Nat.totient r : ℝ)
        = ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ) *
            ∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r),
              ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro d _
          ring
      _ = _ := by
          rw [hcast]
          split_ifs <;> simp
  refine (sum_congr rfl h1).trans ?_
  rw [sum_comm' (t' := Icc 1 Q0)
    (s' := fun r => (Icc 1 Q0).filter (fun d => q ∣ d ∧ d ∣ r))
    (h := by
      intro d r
      simp only [mem_filter]
      tauto)]
  refine (sum_congr rfl h2).trans ?_
  rw [sum_ite_eq' (Icc 1 Q0) q
    (fun r => ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ))]
  by_cases h : q ≤ Q0
  · have hmem : q ∈ Icc 1 Q0 := mem_Icc.mpr ⟨hq, h⟩
    rw [if_pos hmem, if_pos h]
  · have hmem : q ∉ Icc 1 Q0 := fun hmem => h (mem_Icc.mp hmem).2
    rw [if_neg hmem, if_neg h]

end Goldbach
