import Mathlib

-- Decomposition of L-goldbach-cut-e4616dff33c8318f3f093a3a:
-- Unpack cardFactors (N - p) = 3 ∧ Squarefree (N - p) into the canonical strictly ordered
-- prime-triple factorization q₁ < q₂ < q₃ via iterated minFac, and split at the Type-I
-- Bombieri-Vinogradov product threshold (q₁ * q₂)^12 ≤ N^5 versus the bilinear core N^5 < (q₁ * q₂)^12.
-- child 1 zh: 在充分大偶数 N 的中心粗糙候选中，补数分解为严格递增三素数乘积 q₁ < q₂ < q₃ 且满足 (q₁ * q₂)^12 ≤ N^5 的候选个数至多占候选总数的 1/20。
-- child 1 en: For all sufficiently large even N, central rough candidates whose complement factors into strictly increasing primes q₁ < q₂ < q₃ with (q₁ * q₂)^12 ≤ N^5 number at most 1/20 of the central candidate set.
-- child 2 zh: 存在固定 δ > 0，使充分大偶数 N 的中心粗糙候选中，补数分解为严格递增三素数乘积 q₁ < q₂ < q₃ 且处于双线性区间 N^5 < (q₁ * q₂)^12 的候选个数至多占候选总数的 (1/4 − δ)。
-- child 2 en: For some fixed δ > 0 and all sufficiently large even N, central rough candidates whose complement factors into strictly increasing primes q₁ < q₂ < q₃ with N^5 < (q₁ * q₂)^12 number at most (1/4 − δ) of the central candidate set.

theorem Conjectures.Cuts.Cut3ecc9e2b5217be2acdac94b8
    (h₁ :
      let C := fun N : ℕ => (Finset.range N).filter (fun p =>
        Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((C N).filter (fun p =>
          let m := N - p
          let q₁ := m.minFac
          let q₂ := (m / q₁).minFac
          let q₃ := m / q₁ / q₂
          Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
            q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ = m ∧ (q₁ * q₂) ^ 12 ≤ N ^ 5)).card : ℝ) ≤
          (1 / 20 : ℝ) * ((C N).card : ℝ))
    (h₂ :
      let C := fun N : ℕ => (Finset.range N).filter (fun p =>
        Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((C N).filter (fun p =>
          let m := N - p
          let q₁ := m.minFac
          let q₂ := (m / q₁).minFac
          let q₃ := m / q₁ / q₂
          Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
            q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ = m ∧ N ^ 5 < (q₁ * q₂) ^ 12)).card : ℝ) ≤
          (1 / 4 - δ) * ((C N).card : ℝ)) : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ↑{x7 ∈ x1 x4 | ArithmeticFunction.cardFactors (x4 - x7) = (3 : ℕ) ∧ Squarefree (x4 - x7)}.card ≤ ((3 / 10 : ℝ) - x2) * ↑(x1 x4).card) := by
  have factor_step : ∀ {k : ℕ}, k ≠ 0 → Squarefree k → 1 < k →
      let q := k.minFac
      let s := k / q
      Nat.Prime q ∧ q * s = k ∧ s ≠ 0 ∧ Squarefree s ∧ ¬ (q ∣ s) ∧
        ArithmeticFunction.cardFactors k = 1 + ArithmeticFunction.cardFactors s ∧
        (1 < s → q < s.minFac) := by
    intro k hk0 hsq hk1
    dsimp only
    set q := k.minFac
    set s := k / q
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ k := Nat.minFac_dvd k
    have hmul : q * s = k := Nat.mul_div_cancel' hq_dvd
    have hs0 : s ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmul
      exact hk0 hmul.symm
    have hsq_s : Squarefree s := by
      rw [← hmul] at hsq
      exact hsq.of_mul_right
    have hnot_dvd : ¬ (q ∣ s) := by
      rintro ⟨t, hst⟩
      have hqq : q * q ∣ k := ⟨t, by rw [← hmul, hst]; ring⟩
      have hq1 : q = 1 := Nat.isUnit_iff.mp (hsq q hqq)
      have hq2 : 2 ≤ q := hq_prime.two_le
      omega
    have hcf : ArithmeticFunction.cardFactors k = 1 + ArithmeticFunction.cardFactors s := by
      rw [← hmul, ArithmeticFunction.cardFactors_mul hq_prime.ne_zero hs0,
        ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hq_prime]
    have hlt : 1 < s → q < s.minFac := by
      intro hs1
      have hqs_prime : Nat.Prime s.minFac := Nat.minFac_prime (by omega)
      have hqs_dvd_s : s.minFac ∣ s := Nat.minFac_dvd s
      have hqs_dvd_k : s.minFac ∣ k := dvd_trans hqs_dvd_s ⟨q, by rw [← hmul, mul_comm]⟩
      have hle : q ≤ s.minFac := Nat.minFac_le_of_dvd hqs_prime.two_le hqs_dvd_k
      refine lt_of_le_of_ne hle ?_
      intro heq
      rw [← heq] at hqs_dvd_s
      exact hnot_dvd hqs_dvd_s
    exact ⟨hq_prime, hmul, hs0, hsq_s, hnot_dvd, hcf, hlt⟩
  have unpack_triple : ∀ {m : ℕ}, 1 < m → ArithmeticFunction.cardFactors m = 3 → Squarefree m →
      let q₁ := m.minFac
      let q₂ := (m / q₁).minFac
      let q₃ := m / q₁ / q₂
      Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
        q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ = m := by
    intro m hm1 hcf3 hsqm
    dsimp only
    have hm0 : m ≠ 0 := by omega
    obtain ⟨hq₁, hmul₁, hr0, hsqr, _, hcfr, hlt₁⟩ := factor_step hm0 hsqm hm1
    set q₁ := m.minFac
    set r := m / q₁
    have hcfr2 : ArithmeticFunction.cardFactors r = 2 := by omega
    have hr1 : 1 < r := by
      have hpos : 0 < ArithmeticFunction.cardFactors r := by omega
      exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mp hpos
    have hq₁_lt_q₂ : q₁ < r.minFac := hlt₁ hr1
    obtain ⟨hq₂, hmul₂, hq₃0, _, _, hcfq₃, hlt₂⟩ := factor_step hr0 hsqr hr1
    set q₂ := r.minFac
    set q₃ := r / q₂
    have hcfq₃1 : ArithmeticFunction.cardFactors q₃ = 1 := by omega
    have hq₃ : Nat.Prime q₃ := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcfq₃1
    have hq₂_lt_q₃ : q₂ < q₃ := by
      have h1 : q₂ < q₃.minFac := hlt₂ hq₃.one_lt
      rwa [hq₃.minFac_eq] at h1
    have hprod : q₁ * q₂ * q₃ = m := by
      rw [mul_assoc, hmul₂, hmul₁]
    exact ⟨hq₁, hq₂, hq₃, hq₁_lt_q₂, hq₂_lt_q₃, hprod⟩
  dsimp only at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨δ, hδ, N₂, hN₂⟩ := h₂
  refine ⟨δ, hδ, max N₁ N₂, fun N hN hEven => ?_⟩
  let C : Finset ℕ := {p ∈ Finset.range N |
    Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5}
  let T : Finset ℕ := {p ∈ C |
    ArithmeticFunction.cardFactors (N - p) = 3 ∧ Squarefree (N - p)}
  let T₁ : Finset ℕ := C.filter (fun p =>
    let m := N - p
    let q₁ := m.minFac
    let q₂ := (m / q₁).minFac
    let q₃ := m / q₁ / q₂
    Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ = m ∧ (q₁ * q₂) ^ 12 ≤ N ^ 5)
  let T₂ : Finset ℕ := C.filter (fun p =>
    let m := N - p
    let q₁ := m.minFac
    let q₂ := (m / q₁).minFac
    let q₃ := m / q₁ / q₂
    Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
      q₁ < q₂ ∧ q₂ < q₃ ∧ q₁ * q₂ * q₃ = m ∧ N ^ 5 < (q₁ * q₂) ^ 12)
  have hsub : T ⊆ T₁ ∪ T₂ := by
    intro p hp
    obtain ⟨hpC, hcf, hsq⟩ := Finset.mem_filter.mp hp
    have hm1 : 1 < N - p := (Finset.mem_filter.mp hpC).2.2.2.2.1
    obtain ⟨hq₁, hq₂, hq₃, h12, h23, hprod⟩ := unpack_triple hm1 hcf hsq
    by_cases hpow : ((N - p).minFac * ((N - p) / (N - p).minFac).minFac) ^ 12 ≤ N ^ 5
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hpC, hq₁, hq₂, hq₃, h12, h23, hprod, hpow⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hpC, hq₁, hq₂, hq₃, h12, h23, hprod, lt_of_not_ge hpow⟩)
  have hcard_nat : T.card ≤ T₁.card + T₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le T₁ T₂)
  have hcard : (T.card : ℝ) ≤ (T₁.card : ℝ) + (T₂.card : ℝ) := by
    exact_mod_cast hcard_nat
  have hb₁ : (T₁.card : ℝ) ≤ (1 / 20 : ℝ) * (C.card : ℝ) :=
    hN₁ N ((le_max_left N₁ N₂).trans hN) hEven
  have hb₂ : (T₂.card : ℝ) ≤ (1 / 4 - δ) * (C.card : ℝ) :=
    hN₂ N ((le_max_right N₁ N₂).trans hN) hEven
  change (T.card : ℝ) ≤ ((3 / 10 : ℝ) - δ) * (C.card : ℝ)
  linarith
