import Mathlib

-- Role-switching cube-root split of L-goldbach-cut-5cc021679356f45c4050e429.
-- Context from parent L-goldbach-central-rough-chen-mass and discussion 5481:
-- the central rough-semiprime count asks for at least (27/25)*C0*D*N/(log N)^2
-- primes p in [N/4, 3N/4] whose complement N-p = q1*q2 is a product of two primes
-- above N^(1/6) (true heuristic constant ln 5 approx 1.6094). The only prior cut
-- on this task split at a fixed constant 20. Here we separate the two distinct
-- sieve regimes at the cube-root switching threshold N^(1/3):
-- child 1 zh: 角色互换双线性带（N^(1/6) < q₁ ≤ N^(1/3)）：对素因子 q₁ 与互补素因子 q₂ 求和，使 N - q₁ q₂ 为落入中央区间 [N/4, 3N/4] 的素数，总计数至少为 (7/10)·C₀·D·N/(log N)²。
-- child 1 en: Role-switched bilinear band (N < q1^6 and q1^3 <= N): summing over prime factors q1 and prime cofactors q2 whose prime complement N - q1*q2 lies in [N/4, 3N/4] yields at least (7/10)*C0*D*N/(log N)^2 pairs.
-- child 2 zh: 立方根粗糙对称半素数带（q₁ > N^(1/3)）：中央区间 [(N+3)/4, 3N/4] 内使补数 N-p 可分解为两个均超过 N^(1/3) 的递增素因子之积的素数 p 至少有 (19/50)·C₀·D·N/(log N)² 个。
-- child 2 en: Cube-root-rough symmetric semiprime band (N < q1^3): at least (19/50)*C0*D*N/(log N)^2 primes p in [(N+3)/4, 3N/4] have complement N-p equal to a product q1*q2 of primes with N < q1^3 and q1 <= q2.

theorem Conjectures.Cuts.Cutde7ecdcbd1a96be2a1bbc7c4
    (h₁ : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
      let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1;
      let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2);
      let Q := (Finset.range (N + 1)).filter (fun q₁ => Nat.Prime q₁ ∧ N < q₁ ^ 6 ∧ q₁ ^ 3 ≤ N);
      (7 / 10 : ℝ) * (C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤
        ∑ q₁ ∈ Q, (((Finset.Icc 1 (N / q₁)).filter (fun q₂ =>
          Nat.Prime q₂ ∧ Nat.Prime (N - q₁ * q₂) ∧
          N ≤ 4 * (N - q₁ * q₂) ∧ 4 * (N - q₁ * q₂) ≤ 3 * N)).card : ℝ))
    (h₂ : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → Even N →
      let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1;
      let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2);
      (19 / 50 : ℝ) * (C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤
        (((Finset.Icc ((N + 3) / 4) ((3 * N) / 4)).filter (fun p =>
          Nat.Prime p ∧ ∃ q₁ ∈ Finset.Icc 2 N, ∃ q₂ ∈ Finset.Icc q₁ N,
            Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ N < q₁ ^ 3 ∧ q₁ * q₂ = N - p)).card : ℝ)) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (27 / 25 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5).minFac ∧ Nat.Prime ((x2 - x5) / (x2 - x5).minFac) ∧ x2 < (x2 - x5).minFac ^ (6 : ℕ)}.card : ℝ)) := by
  classical
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max (max N₁ N₂) 65, ?_⟩
  intro N hN hEven
  have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_65 : 65 ≤ N := le_trans (le_max_right _ _) hN
  -- Semiprime least-prime-factor characterization: if q₁ ≤ q₂ are primes, (q₁ * q₂).minFac = q₁
  have hminFac_mul : ∀ {q₁ q₂ : ℕ}, Nat.Prime q₁ → Nat.Prime q₂ → q₁ ≤ q₂ →
      (q₁ * q₂).minFac = q₁ ∧ (q₁ * q₂) / (q₁ * q₂).minFac = q₂ := by
    intro q₁ q₂ hq₁ hq₂ hle
    have hq₁2 : 2 ≤ q₁ := hq₁.two_le
    have hq₂2 : 2 ≤ q₂ := hq₂.two_le
    have hne1 : q₁ * q₂ ≠ 1 := by nlinarith
    have hr_prime : Nat.Prime (q₁ * q₂).minFac := Nat.minFac_prime hne1
    have hr_dvd : (q₁ * q₂).minFac ∣ q₁ * q₂ := Nat.minFac_dvd (q₁ * q₂)
    have hr_le : (q₁ * q₂).minFac ≤ q₁ := Nat.minFac_le_of_dvd hq₁2 (dvd_mul_right q₁ q₂)
    have hmin_eq : (q₁ * q₂).minFac = q₁ := by
      rcases hr_prime.dvd_mul.mp hr_dvd with hd1 | hd2
      · rcases hq₁.eq_one_or_self_of_dvd _ hd1 with h1 | hself
        · exact False.elim (hr_prime.ne_one h1)
        · exact hself
      · rcases hq₂.eq_one_or_self_of_dvd _ hd2 with h1 | hself
        · exact False.elim (hr_prime.ne_one h1)
        · omega
    refine ⟨hmin_eq, ?_⟩
    rw [hmin_eq]
    exact Nat.mul_div_right q₂ hq₁.pos
  let S_all := (Finset.range (N + 1)).filter (fun p =>
    Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧
    Nat.Prime (N - p).minFac ∧ Nat.Prime ((N - p) / (N - p).minFac) ∧ N < (N - p).minFac ^ 6)
  let S_low := S_all.filter (fun p => (N - p).minFac ^ 3 ≤ N)
  let S_high := S_all.filter (fun p => N < (N - p).minFac ^ 3)
  let Q := (Finset.range (N + 1)).filter (fun q₁ => Nat.Prime q₁ ∧ N < q₁ ^ 6 ∧ q₁ ^ 3 ≤ N)
  let R := fun q₁ : ℕ => (Finset.Icc 1 (N / q₁)).filter (fun q₂ =>
    Nat.Prime q₂ ∧ Nat.Prime (N - q₁ * q₂) ∧
    N ≤ 4 * (N - q₁ * q₂) ∧ 4 * (N - q₁ * q₂) ≤ 3 * N)
  have hq_le : ∀ {a b : ℕ}, a ^ 3 ≤ N → a * b ≤ N → 4 * (N - a * b) ≤ 3 * N → a ≤ b := by
    intro a b ha3 hab hpU
    by_contra hgt
    have hab_sq : a * b ≤ a ^ 2 := by
      calc a * b ≤ a * a := Nat.mul_le_mul_left a (by omega)
        _ = a ^ 2 := by ring
    have hN_le_4ab : N ≤ 4 * (a * b) := by omega
    have hN_le_4sq : N ≤ 4 * a ^ 2 := le_trans hN_le_4ab (Nat.mul_le_mul_left 4 hab_sq)
    have hcube1 : N ^ 3 ≤ (4 * a ^ 2) ^ 3 := Nat.pow_le_pow_left hN_le_4sq 3
    have hcube2 : (4 * a ^ 2) ^ 3 = 64 * (a ^ 3) ^ 2 := by ring
    have hcube3 : 64 * (a ^ 3) ^ 2 ≤ 64 * N ^ 2 :=
      Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left ha3 2)
    have hcube4 : 65 * N ^ 2 ≤ N ^ 3 := by
      calc 65 * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hN_65
        _ = N ^ 3 := by ring
    have hNpos2 : 0 < N ^ 2 := by positivity
    nlinarith
  -- Role-switching injection from Q.sigma R into S_low
  have hlow_card : (∑ q₁ ∈ Q, (R q₁).card) ≤ S_low.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ => N - x.1 * x.2) ?_ ?_
    · rintro ⟨q₁, q₂⟩ hx
      obtain ⟨hq₁Q, hq₂R⟩ := Finset.mem_sigma.mp hx
      change q₁ ∈ Q at hq₁Q
      change q₂ ∈ R q₁ at hq₂R
      change N - q₁ * q₂ ∈ S_low
      obtain ⟨_, hq₁P, hq₁6, hq₁3⟩ := Finset.mem_filter.mp hq₁Q
      obtain ⟨hq₂Icc, hq₂P, hpP, hpL, hpU⟩ := Finset.mem_filter.mp hq₂R
      have hprod_le : q₁ * q₂ ≤ N :=
        (Nat.mul_le_mul_left q₁ (Finset.mem_Icc.mp hq₂Icc).2).trans (Nat.mul_div_le N q₁)
      have hN_sub : N - (N - q₁ * q₂) = q₁ * q₂ := by omega
      have hq₁_le_q₂ : q₁ ≤ q₂ := hq_le hq₁3 hprod_le hpU
      obtain ⟨hmf, hdiv⟩ := hminFac_mul hq₁P hq₂P hq₁_le_q₂
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpP, hpL, hpU, ?_, ?_, ?_⟩, ?_⟩
      · exact Finset.mem_range.mpr (by omega)
      · rw [hN_sub, hmf]; exact hq₁P
      · rw [hN_sub, hdiv]; exact hq₂P
      · rw [hN_sub, hmf]; exact hq₁6
      · rw [hN_sub, hmf]; exact hq₁3
    · rintro ⟨q₁, q₂⟩ hx ⟨q₁', q₂'⟩ hy heq
      obtain ⟨hq₁Q, hq₂R⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hq₁Q', hq₂R'⟩ := Finset.mem_sigma.mp hy
      change q₁ ∈ Q at hq₁Q
      change q₂ ∈ R q₁ at hq₂R
      change q₁' ∈ Q at hq₁Q'
      change q₂' ∈ R q₁' at hq₂R'
      change N - q₁ * q₂ = N - q₁' * q₂' at heq
      obtain ⟨_, hq₁P, _, hq₁3⟩ := Finset.mem_filter.mp hq₁Q
      obtain ⟨_, hq₁P', _, hq₁3'⟩ := Finset.mem_filter.mp hq₁Q'
      obtain ⟨hq₂Icc, hq₂P, _, _, hpU⟩ := Finset.mem_filter.mp hq₂R
      obtain ⟨hq₂Icc', hq₂P', _, _, hpU'⟩ := Finset.mem_filter.mp hq₂R'
      have hprod_le : q₁ * q₂ ≤ N :=
        (Nat.mul_le_mul_left q₁ (Finset.mem_Icc.mp hq₂Icc).2).trans (Nat.mul_div_le N q₁)
      have hprod_le' : q₁' * q₂' ≤ N :=
        (Nat.mul_le_mul_left q₁' (Finset.mem_Icc.mp hq₂Icc').2).trans (Nat.mul_div_le N q₁')
      have hprod_eq : q₁ * q₂ = q₁' * q₂' := by omega
      have hle : q₁ ≤ q₂ := hq_le hq₁3 hprod_le hpU
      have hle' : q₁' ≤ q₂' := hq_le hq₁3' hprod_le' hpU'
      obtain ⟨hmf, hdiv⟩ := hminFac_mul hq₁P hq₂P hle
      obtain ⟨hmf', hdiv'⟩ := hminFac_mul hq₁P' hq₂P' hle'
      have hq₁_eq : q₁ = q₁' := by rw [← hmf, hprod_eq, hmf']
      subst hq₁_eq
      have hq₂_eq : q₂ = q₂' := by rw [← hdiv, hprod_eq, hdiv']
      subst hq₂_eq
      rfl
  -- Inclusion of cube-root-rough semiprime witness set into S_high
  let H_set := (Finset.Icc ((N + 3) / 4) ((3 * N) / 4)).filter (fun p =>
    Nat.Prime p ∧ ∃ q₁ ∈ Finset.Icc 2 N, ∃ q₂ ∈ Finset.Icc q₁ N,
      Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ N < q₁ ^ 3 ∧ q₁ * q₂ = N - p)
  have hhigh_sub : H_set ⊆ S_high := by
    intro p hp
    obtain ⟨hpIcc, hpP, q₁, hq₁Icc, q₂, hq₂Icc, hq₁P, hq₂P, hq₁3, hprod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpL_div, hpU_div⟩ := Finset.mem_Icc.mp hpIcc
    have hle : q₁ ≤ q₂ := (Finset.mem_Icc.mp hq₂Icc).1
    obtain ⟨hmf, hdiv⟩ := hminFac_mul hq₁P hq₂P hle
    have hq₁_pos : 1 ≤ q₁ ^ 3 := Nat.one_le_pow 3 q₁ hq₁P.pos
    have hq₁6 : N < q₁ ^ 6 := by
      have h36 : q₁ ^ 3 ≤ q₁ ^ 6 := by
        calc q₁ ^ 3 = q₁ ^ 3 * 1 := (mul_one _).symm
          _ ≤ q₁ ^ 3 * q₁ ^ 3 := Nat.mul_le_mul_left (q₁ ^ 3) hq₁_pos
          _ = q₁ ^ 6 := by ring
      exact lt_of_lt_of_le hq₁3 h36
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpP, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · omega
    · omega
    · rw [← hprod, hmf]; exact hq₁P
    · rw [← hprod, hdiv]; exact hq₂P
    · rw [← hprod, hmf]; exact hq₁6
    · rw [← hprod, hmf]; exact hq₁3
  have hhigh_card : H_set.card ≤ S_high.card := Finset.card_le_card hhigh_sub
  have hdisj : Disjoint S_low S_high := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hunion_sub : S_low ∪ S_high ⊆ S_all :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have htotal_nat : (∑ q₁ ∈ Q, (R q₁).card) + H_set.card ≤ S_all.card := by
    calc (∑ q₁ ∈ Q, (R q₁).card) + H_set.card
        ≤ S_low.card + S_high.card := Nat.add_le_add hlow_card hhigh_card
      _ = (S_low ∪ S_high).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ S_all.card := Finset.card_le_card hunion_sub
  have htotal_real : (∑ q₁ ∈ Q, ((R q₁).card : ℝ)) + (H_set.card : ℝ) ≤ (S_all.card : ℝ) := by
    have hcast : (((∑ q₁ ∈ Q, (R q₁).card) + H_set.card : ℕ) : ℝ) ≤ (S_all.card : ℝ) := by
      exact_mod_cast htotal_nat
    simpa [Nat.cast_add, Nat.cast_sum] using hcast
  have hb1 := hN₁ N hN_1 hEven
  have hb2 := hN₂ N hN_2 hEven
  dsimp only at hb1 hb2
  change (27 / 25 : ℝ) * (_ * (N : ℝ) / Real.log (N : ℝ) ^ 2) ≤ (S_all.card : ℝ)
  linarith [hb1, hb2, htotal_real]
