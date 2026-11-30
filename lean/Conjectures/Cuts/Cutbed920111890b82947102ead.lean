import Mathlib

-- child 1 zh: 起点为正且窗长达到 N 的 697/800 次幂的移动窗内，补数 N-p 至少为 2 且所有素因子均大于 N^(1/4) 的素数个数至少为 2 C0 D(N) H / (log N)^2。
-- child 1 en: In moving windows with positive start and length at least N^(697/800), the number of primes p whose complement N-p is at least 2 with all prime factors exceeding N^(1/4) is at least 2 C0 D(N) H / (log N)^2.
-- child 2 zh: 在同一移动窗内，补数 N-p 恰好为三个均大于 N^(1/4) 的素数之积的素数个数至多为 C0 D(N) H / (log N)^2。
-- child 2 en: In the same moving windows, the number of primes p whose complement N-p is a product of three primes each exceeding N^(1/4) is at most C0 D(N) H / (log N)^2.

theorem Conjectures.Cuts.Cutbed920111890b82947102ead
    (hRoughLower :
      let C0 : ℝ := ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)
      ∃ N1 : ℕ, ∀ N A H : ℕ,
        N1 ≤ N → Even N → 2 * A ≤ N → A + H ≤ N →
          (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
          0 < A ∧ (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ) →
          let R : Finset ℕ := {p ∈ Finset.Icc A (A + H) | Nat.Prime p ∧ 2 ≤ N - p ∧ (N : ℝ) ^ ((1 : ℝ) / 4) < ((N - p).minFac : ℝ)}
          let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)
          2 * C0 * D * (H : ℝ) / Real.log (N : ℝ) ^ 2 ≤ (R.card : ℝ))
    (hTripleUpper :
      let C0 : ℝ := ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)
      ∃ N2 : ℕ, ∀ N A H : ℕ,
        N2 ≤ N → Even N → 2 * A ≤ N → A + H ≤ N →
          (N : ℝ) ^ (817 / 1000 : ℝ) ≤ (H : ℝ) →
          0 < A ∧ (N : ℝ) ^ (697 / 800 : ℝ) ≤ (H : ℝ) →
          let T : Finset ℕ := {p ∈ Finset.Icc A (A + H) | Nat.Prime p ∧ Nat.Prime (N - p).minFac ∧ Nat.Prime ((N - p) / (N - p).minFac).minFac ∧ Nat.Prime (((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac) ∧ (N : ℝ) ^ ((1 : ℝ) / 4) < ((N - p).minFac : ℝ) ∧ (N - p).minFac ≤ ((N - p) / (N - p).minFac).minFac ∧ ((N - p) / (N - p).minFac).minFac ≤ ((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac ∧ (N - p).minFac * ((N - p) / (N - p).minFac).minFac * (((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac) = N - p}
          let D : ℝ := ∏ p ∈ N.primeFactors with 2 < p, ((p : ℝ) - 1) / ((p : ℝ) - 2)
          (T.card : ℝ) ≤ 1 * C0 * D * (H : ℝ) / Real.log (N : ℝ) ^ 2) :
    (have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   (0 : ℕ) < x5 ∧ (↑x4 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x6 : ℝ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (Nat.Prime (x4 - x13) ∨ Nat.Prime (x4 - x13).minFac ∧ Nat.Prime ((x4 - x13) / (x4 - x13).minFac))};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ)) := by
  dsimp only at hRoughLower hTripleUpper ⊢
  obtain ⟨N1, hR⟩ := hRoughLower
  obtain ⟨N2, hT⟩ := hTripleUpper
  refine ⟨1, by norm_num, max N1 N2, ?_⟩
  intro N A H hN hEven h2A hAH h817 h697
  have hR_bound := hR N A H ((le_max_left _ _).trans hN) hEven h2A hAH h817 h697
  have hT_bound := hT N A H ((le_max_right _ _).trans hN) hEven h2A hAH h817 h697
  have rough_mem_pair_or_triple :
      ∀ {m : ℕ}, 2 ≤ m → m ≤ N → (N : ℝ) ^ ((1 : ℝ) / 4) < (m.minFac : ℝ) →
        (Nat.Prime m ∨ Nat.Prime m.minFac ∧ Nat.Prime (m / m.minFac)) ∨
          (Nat.Prime m.minFac ∧ Nat.Prime (m / m.minFac).minFac ∧
            Nat.Prime ((m / m.minFac) / (m / m.minFac).minFac) ∧
            (N : ℝ) ^ ((1 : ℝ) / 4) < (m.minFac : ℝ) ∧
            m.minFac ≤ (m / m.minFac).minFac ∧
            (m / m.minFac).minFac ≤ (m / m.minFac) / (m / m.minFac).minFac ∧
            m.minFac * (m / m.minFac).minFac * ((m / m.minFac) / (m / m.minFac).minFac) = m) := by
    intro m hm2 hmN hmin
    set q1 := m.minFac
    have hq1 : Nat.Prime q1 := Nat.minFac_prime (by omega)
    have hq1_dvd : q1 ∣ m := Nat.minFac_dvd m
    set m1 := m / q1
    have hm1_eq : q1 * m1 = m := Nat.mul_div_cancel' hq1_dvd
    have hm1_pos : 0 < m1 := Nat.div_pos (Nat.le_of_dvd (by omega) hq1_dvd) hq1.pos
    by_cases hm1_one : m1 = 1
    · left
      left
      have hmq1 : m = q1 := by rw [← hm1_eq, hm1_one, mul_one]
      rwa [hmq1]
    · set q2 := m1.minFac
      have hq2 : Nat.Prime q2 := Nat.minFac_prime hm1_one
      have hq2_dvd : q2 ∣ m1 := Nat.minFac_dvd m1
      have hq2_dvd_m : q2 ∣ m := dvd_trans hq2_dvd (Nat.div_dvd_of_dvd hq1_dvd)
      have hq1_le_q2 : q1 ≤ q2 := Nat.minFac_le_of_dvd hq2.two_le hq2_dvd_m
      set m2 := m1 / q2
      have hm2_eq : q2 * m2 = m1 := Nat.mul_div_cancel' hq2_dvd
      have hm2_pos : 0 < m2 := Nat.div_pos (Nat.le_of_dvd hm1_pos hq2_dvd) hq2.pos
      by_cases hm2_one : m2 = 1
      · left
        right
        refine ⟨hq1, ?_⟩
        have hm1q2 : m1 = q2 := by rw [← hm2_eq, hm2_one, mul_one]
        rwa [hm1q2]
      · set q3 := m2.minFac
        have hq3 : Nat.Prime q3 := Nat.minFac_prime hm2_one
        have hq3_dvd : q3 ∣ m2 := Nat.minFac_dvd m2
        have hq3_dvd_m1 : q3 ∣ m1 := dvd_trans hq3_dvd (Nat.div_dvd_of_dvd hq2_dvd)
        have hq2_le_q3 : q2 ≤ q3 := Nat.minFac_le_of_dvd hq3.two_le hq3_dvd_m1
        set m3 := m2 / q3
        have hm3_eq : q3 * m3 = m2 := Nat.mul_div_cancel' hq3_dvd
        have hm3_pos : 0 < m3 := Nat.div_pos (Nat.le_of_dvd hm2_pos hq3_dvd) hq3.pos
        by_cases hm3_one : m3 = 1
        · right
          have hm2_q3 : m2 = q3 := by rw [← hm3_eq, hm3_one, mul_one]
          refine ⟨hq1, hq2, ?_, hmin, hq1_le_q2, ?_, ?_⟩
          · rwa [hm2_q3]
          · rwa [hm2_q3]
          · calc
              q1 * q2 * m2 = q1 * (q2 * m2) := by rw [mul_assoc]
              _ = q1 * m1 := by rw [hm2_eq]
              _ = m := hm1_eq
        · exfalso
          set q4 := m3.minFac
          have hq4 : Nat.Prime q4 := Nat.minFac_prime hm3_one
          have hq4_dvd_m3 : q4 ∣ m3 := Nat.minFac_dvd m3
          have hq4_le_m3 : q4 ≤ m3 := Nat.le_of_dvd hm3_pos hq4_dvd_m3
          have hq4_dvd_m : q4 ∣ m :=
            dvd_trans hq4_dvd_m3
              (dvd_trans (Nat.div_dvd_of_dvd hq3_dvd)
                (dvd_trans (Nat.div_dvd_of_dvd hq2_dvd) (Nat.div_dvd_of_dvd hq1_dvd)))
          have hq1_le_q4 : q1 ≤ q4 := Nat.minFac_le_of_dvd hq4.two_le hq4_dvd_m
          have hq1_le_m3 : q1 ≤ m3 := le_trans hq1_le_q4 hq4_le_m3
          have hq1_le_q3 : q1 ≤ q3 := le_trans hq1_le_q2 hq2_le_q3
          have hprod_eq : q1 * q2 * q3 * m3 = m := by
            calc
              q1 * q2 * q3 * m3 = q1 * (q2 * (q3 * m3)) := by ring
              _ = q1 * (q2 * m2) := by rw [hm3_eq]
              _ = q1 * m1 := by rw [hm2_eq]
              _ = m := hm1_eq
          have hpow_le_m : q1 ^ 4 ≤ m := by
            calc
              q1 ^ 4 = q1 * q1 * q1 * q1 := by ring
              _ ≤ q1 * q2 * q3 * m3 := by gcongr
              _ = m := hprod_eq
          have hpow_le_N : (q1 : ℝ) ^ 4 ≤ (N : ℝ) := by
            exact_mod_cast le_trans hpow_le_m hmN
          have hN_lt : (N : ℝ) < (q1 : ℝ) ^ 4 := by
            have h0 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg N) _
            have hlt4 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (q1 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ hmin h0 (by norm_num)
            have hrpow4 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (N : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
              norm_num
            linarith
          linarith
  let R : Finset ℕ :=
    {p ∈ Finset.Icc A (A + H) |
      Nat.Prime p ∧ 2 ≤ N - p ∧ (N : ℝ) ^ ((1 : ℝ) / 4) < ((N - p).minFac : ℝ)}
  let S : Finset ℕ :=
    {p ∈ Finset.Icc A (A + H) |
      Nat.Prime p ∧
        (Nat.Prime (N - p) ∨
          Nat.Prime (N - p).minFac ∧ Nat.Prime ((N - p) / (N - p).minFac))}
  let T : Finset ℕ :=
    {p ∈ Finset.Icc A (A + H) |
      Nat.Prime p ∧ Nat.Prime (N - p).minFac ∧
        Nat.Prime ((N - p) / (N - p).minFac).minFac ∧
        Nat.Prime (((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac) ∧
        (N : ℝ) ^ ((1 : ℝ) / 4) < ((N - p).minFac : ℝ) ∧
        (N - p).minFac ≤ ((N - p) / (N - p).minFac).minFac ∧
        ((N - p) / (N - p).minFac).minFac ≤
          ((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac ∧
        (N - p).minFac * ((N - p) / (N - p).minFac).minFac *
          (((N - p) / (N - p).minFac) / ((N - p) / (N - p).minFac).minFac) = N - p}
  have hsub : R ⊆ S ∪ T := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpI, hpPrime, hm2, hmin⟩
    have hmN : N - p ≤ N := Nat.sub_le N p
    rcases rough_mem_pair_or_triple hm2 hmN hmin with hP2 | hP3
    · exact Finset.mem_union_left T (Finset.mem_filter.mpr ⟨hpI, hpPrime, hP2⟩)
    · exact Finset.mem_union_right S (Finset.mem_filter.mpr ⟨hpI, hpPrime, hP3⟩)
  have hcard_nat : R.card ≤ S.card + T.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le S T)
  have hcard_real : (R.card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast hcard_nat
  change _ ≤ (R.card : ℝ) at hR_bound
  change (T.card : ℝ) ≤ _ at hT_bound
  change _ ≤ (S.card : ℝ)
  set C0 : ℝ := ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)
  set D : ℝ := ∏ p ∈ N.primeFactors with (2 : ℕ) < p, ((p : ℝ) - (1 : ℝ)) / ((p : ℝ) - (2 : ℝ))
  set M : ℝ := C0 * D * (H : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ)
  have hR_eq : 2 * C0 * D * (H : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ) = 2 * M := by
    dsimp only [M]
    ring
  have hT_eq : 1 * C0 * D * (H : ℝ) / Real.log (N : ℝ) ^ (2 : ℕ) = M := by
    dsimp only [M]
    ring
  rw [hR_eq] at hR_bound
  rw [hT_eq] at hT_bound ⊢
  linarith
