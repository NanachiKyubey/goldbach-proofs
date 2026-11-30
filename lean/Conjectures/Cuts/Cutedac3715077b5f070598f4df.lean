import Mathlib
import Conjectures.TwinPrimes.PositiveProduct

-- child 1 zh: 在中央半区间六次方根粗筛候选集上，无切换陈氏线性筛加权计数（总候选数减去立方根以下素因子整除子筛之半）至少为 (53/25) C₀ D N / (log N)²。
-- child 1 en: On the sixth-root-rough central prime candidate set, the unswitched Chen linear-sieve weighted count (total rough candidates minus half the prime-divisor subsieve up to the cube root) is at least (53/25) C₀ D N / (log N)².
-- child 2 zh: 经角色互换后，由一个 (N^(1/6), N^(1/3)] 内素因子与两个大于 N^(1/3) 的递增素因子乘积构成的中央区间素数补数三元组个数至多为 (13/50) C₀ D N / (log N)²。
-- child 2 en: After role switching, the number of ordered prime triples with one factor in (N^(1/6), N^(1/3)] and two strictly larger factors above N^(1/3) whose complement N - q₁ q₂ q₃ is a central prime is at most (13/50) C₀ D N / (log N)².

theorem Conjectures.Cuts.Cutedac3715077b5f070598f4df
    (h₁ : (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1;
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N →
        let R := (Finset.range (N + 1)).filter (fun p =>
          Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 6);
        let Q := (Finset.range (N + 1)).filter (fun q => Nat.Prime q ∧ N < q ^ 6 ∧ q ^ 3 ≤ N);
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2);
        (53 / 25 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
          (R.card : ℝ) - (1 / 2 : ℝ) * ∑ q ∈ Q, ((R.filter (fun p => q ∣ N - p)).card : ℝ)))
    (h₂ : (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1;
      ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → Even N →
        let Q := (Finset.range (N + 1)).filter (fun q => Nat.Prime q ∧ N < q ^ 6 ∧ q ^ 3 ≤ N);
        let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2);
        (∑ q₁ ∈ Q, ∑ q₂ ∈ (Finset.Ioc q₁ (N / q₁)).filter (fun q₂ => Nat.Prime q₂ ∧ N < q₂ ^ 3),
          (((Finset.Ioc q₂ (N / (q₁ * q₂))).filter (fun q₃ =>
            Nat.Prime q₃ ∧ Nat.Prime (N - q₁ * q₂ * q₃) ∧
            N ≤ 4 * (N - q₁ * q₂ * q₃) ∧ 4 * (N - q₁ * q₂ * q₃) ≤ 3 * N)).card : ℝ)) ≤
          (13 / 50 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let S := (Finset.range (N+1)).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ (Nat.Prime (N-p) ∨ (N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac) ∧ N < (N-p).minFac^6)); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); (99/50 : ℝ)*C₀*D*(N : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ)) := by
  classical
  intro C₀
  have hC₀_pos : 0 < C₀ := Conjectures.TwinPrimes.PositiveProduct
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂

  -- Telescoping reciprocal-square tail for non-squarefree rough complements
  have hTail : ∀ (z k : ℕ), 1 ≤ z →
      (∑ i ∈ Finset.range k, (1 : ℝ) / ((z + i + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / (z : ℝ) - 1 / ((z + k : ℕ) : ℝ) := by
    intro z k hz
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((z + k + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((z + k : ℕ) : ℝ) - 1 / ((z + k + 1 : ℕ) : ℝ) := by
        let x : ℝ := (z + k : ℕ)
        have hx : 0 < x := by
          dsimp [x]
          exact_mod_cast (show 0 < z + k by omega)
        have hcast : ((z + k + 1 : ℕ) : ℝ) = x + 1 := by
          dsimp [x]
          push_cast
          ring
        rw [hcast]
        field_simp
        nlinarith
      change _ ≤ 1 / (z : ℝ) - 1 / ((z + k + 1 : ℕ) : ℝ)
      linarith

  have hMultiples : ∀ (N d : ℕ),
      ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    intro N d
    have hs : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
        (Finset.range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      omega
    rw [hs, Nat.card_multiples']

  have hSqCount : ∀ (N z : ℕ), 1 ≤ z → z ^ 6 ≤ N →
      let R := (Finset.range (N + 1)).filter (fun p =>
        Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 6)
      z * (R.filter (fun p => ¬ Squarefree (N - p))).card ≤ N := by
    intro N z hz hN R
    let B := R.filter (fun p => ¬ Squarefree (N - p))
    let Mset := fun i : ℕ => (Finset.Icc 1 N).filter (fun m => (z + i + 1) ^ 2 ∣ m)
    have hcover : B.card ≤ ((Finset.range N).biUnion Mset).card := by
      apply Finset.card_le_card_of_injOn (fun p => N - p)
      · intro p hp
        obtain ⟨hpR, hnot⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpRange, _, _, _, hgt1, hrough⟩ := Finset.mem_filter.mp hpR
        rw [Nat.squarefree_iff_prime_squarefree] at hnot
        push Not at hnot
        obtain ⟨q, hq, hdiv⟩ := hnot
        have hqm : q ∣ N - p := dvd_trans (dvd_mul_right q q) hdiv
        have hfac := Nat.minFac_le_of_dvd hq.two_le hqm
        have hqz : z < q := by
          by_contra! hle
          exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (hfac.trans hle) 6) hN)) hrough
        have hqN : q ≤ N - p := Nat.le_of_dvd (by omega) hqm
        have hpLeN : p ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hpRange)
        refine Finset.mem_biUnion.mpr ⟨q - z - 1, Finset.mem_range.mpr (by omega), ?_⟩
        change N - p ∈ Mset (q - z - 1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa only [show z + (q - z - 1) + 1 = q by omega, sq] using hdiv
      · intro p hp q hq heq
        have hpLeN : p ≤ N :=
          Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have hqLeN : q ≤ N :=
          Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        change N - p = N - q at heq
        omega
    have hcards : B.card ≤ ∑ i ∈ Finset.range N, N / (z + i + 1) ^ 2 := by
      have h := hcover.trans Finset.card_biUnion_le
      simpa only [Mset, hMultiples] using h
    have hcast : (B.card : ℝ) ≤ ∑ i ∈ Finset.range N, ((N / (z + i + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcards
    have hterm : ∀ i : ℕ, ((N / (z + i + 1) ^ 2 : ℕ) : ℝ) ≤
        (N : ℝ) * ((1 : ℝ) / ((z + i + 1 : ℕ) : ℝ) ^ 2) := by
      intro i
      rw [mul_one_div, ← Nat.cast_pow]
      exact Nat.cast_div_le
    have hsum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) => hterm i)
    rw [← Finset.mul_sum] at hsum
    have ht : (∑ i ∈ Finset.range N, (1 : ℝ) / ((z + i + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
      (hTail z N hz).trans (sub_le_self _ (by positivity))
    have hR : (B.card : ℝ) ≤ (N : ℝ) / (z : ℝ) := by
      have h1 := hcast.trans (hsum.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)))
      simpa only [mul_one_div] using h1
    have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have hmul := (le_div_iff₀ hzpos).mp hR
    exact_mod_cast (show (z : ℝ) * (B.card : ℝ) ≤ (N : ℝ) by linarith)

  let N_sq : ℕ := max 64 ⌈(230400 / C₀) ^ (12 : ℕ)⌉₊
  refine ⟨max N_sq (max N₁ N₂), ?_⟩
  intro N hN hEven S D

  have hN_sq : N_sq ≤ N := (le_max_left _ _).trans hN
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN_sq
  have hN_ceil : ⌈(230400 / C₀) ^ (12 : ℕ)⌉₊ ≤ N := (le_max_right _ _).trans hN_sq
  have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_ge2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)

  let R := (Finset.range (N + 1)).filter (fun p =>
    Nat.Prime p ∧ N ≤ 4 * p ∧ 4 * p ≤ 3 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 6)
  let Q := (Finset.range (N + 1)).filter (fun q => Nat.Prime q ∧ N < q ^ 6 ∧ q ^ 3 ≤ N)
  let SqBad := R.filter (fun p => ¬ Squarefree (N - p))
  let T₃ := R.filter (fun p =>
    Squarefree (N - p) ∧ (N - p).primeFactors.card = 3 ∧
      ((N - p).primeFactors.filter (fun q => q ^ 3 ≤ N)).card ≤ 1)

  have hD_ge1 : 1 ≤ D := by
    dsimp only [D]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
        (1 : ℝ) ≤ ∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro s
      refine Finset.induction_on s (fun _ => by simp) ?_
      intro p t hpNotMem ih hpt
      rw [Finset.prod_insert hpNotMem]
      have hp2 : 2 < p := hpt p (Finset.mem_insert_self p t)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hfac : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
        (one_le_div (by linarith)).mpr (by linarith)
      have hrest : (1 : ℝ) ≤ ∏ q ∈ t, ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
        ih (fun q hq => hpt q (Finset.mem_insert_of_mem hq))
      nlinarith
    exact haux _ (fun p hp => (Finset.mem_filter.mp hp).2)

  -- Bound 2 * SqBad.card by (1/100) * C₀ * D * N / (log N)^2
  have hSqBudget : 2 * (SqBad.card : ℝ) ≤
      (1 / 100 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    let r : ℝ := (N : ℝ) ^ (1 / 24 : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hr1 : 1 ≤ r := Real.one_le_rpow hN_one (by norm_num)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hr_pow : ∀ j : ℕ, r ^ j = (N : ℝ) ^ ((j : ℝ) / 24) := by
      intro j
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      ring
    have hr24 : r ^ 24 = (N : ℝ) := by
      rw [hr_pow 24]
      norm_num
    let z : ℕ := ⌊r ^ 4⌋₊
    have hz1 : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hr1)
    have hz_le : (z : ℝ) ≤ r ^ 4 := Nat.floor_le (by positivity)
    have hz6 : z ^ 6 ≤ N := by
      have hz6R : ((z ^ 6 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc
          (z : ℝ) ^ 6 ≤ (r ^ 4) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 6
          _ = r ^ 24 := by ring
          _ = (N : ℝ) := hr24
      exact_mod_cast hz6R
    have hzSq : (z : ℝ) * (SqBad.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hSqCount N z hz1 hz6
    have hr4_lt : r ^ 4 ≤ 2 * (z : ℝ) := by
      have hlt := Nat.lt_floor_add_one (r ^ 4)
      have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      change r ^ 4 < (z : ℝ) + 1 at hlt
      linarith
    have hSqR : 2 * (SqBad.card : ℝ) ≤ 4 * r ^ 20 := by
      have hmul4 : r ^ 4 * (2 * (SqBad.card : ℝ)) ≤ r ^ 4 * (4 * r ^ 20) := by
        calc
          r ^ 4 * (2 * (SqBad.card : ℝ)) = 2 * (r ^ 4 * (SqBad.card : ℝ)) := by ring
          _ ≤ 2 * ((2 * (z : ℝ)) * (SqBad.card : ℝ)) := by
            gcongr
          _ = 4 * ((z : ℝ) * (SqBad.card : ℝ)) := by ring
          _ ≤ 4 * r ^ 24 := by linarith [hzSq, hr24]
          _ = r ^ 4 * (4 * r ^ 20) := by ring
      by_contra! hlt
      have hstrict := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < r ^ 4 by positivity)
      linarith
    have hlog_gt0 : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlog_le : Real.log (N : ℝ) ≤ 24 * r := by
      have h := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num : (0 : ℝ) < 1 / 24)
      have hr_eq : (N : ℝ) ^ (1 / 24 : ℝ) / (1 / 24 : ℝ) = 24 * r := by
        dsimp [r]
        ring
      linarith
    have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 576 * r ^ 2 := by
      calc
        (Real.log (N : ℝ)) ^ 2 ≤ (24 * r) ^ 2 := pow_le_pow_left₀ hlog_gt0.le hlog_le 2
        _ = 576 * r ^ 2 := by ring
    have hr2_ge : 230400 / C₀ ≤ r ^ 2 := by
      have hpow12 : (230400 / C₀) ^ (12 : ℕ) ≤ (r ^ 2) ^ (12 : ℕ) := by
        have hN_bound : (230400 / C₀) ^ (12 : ℕ) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
        calc
          (230400 / C₀) ^ (12 : ℕ) ≤ (N : ℝ) := hN_bound
          _ = r ^ 24 := hr24.symm
          _ = (r ^ 2) ^ (12 : ℕ) := by ring
      by_contra! hlt
      have hstrict : (r ^ 2) ^ (12 : ℕ) < (230400 / C₀) ^ (12 : ℕ) :=
        pow_lt_pow_left₀ hlt (by positivity) (by decide)
      linarith
    have hC₀_r2 : 230400 ≤ C₀ * r ^ 2 := by
      have h := (div_le_iff₀ hC₀_pos).mp hr2_ge
      linarith
    apply (le_div_iff₀ (sq_pos_of_pos hlog_gt0)).mpr
    calc
      2 * (SqBad.card : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
          (4 * r ^ 20) * (576 * r ^ 2) :=
        mul_le_mul hSqR hlog_sq (sq_nonneg _) (by positivity)
      _ = 2304 * r ^ 22 := by ring
      _ ≤ (1 / 100 : ℝ) * (C₀ * r ^ 2) * r ^ 22 := by
        have hr22 : 0 ≤ r ^ 22 := by positivity
        nlinarith
      _ = (1 / 100 : ℝ) * C₀ * 1 * (N : ℝ) := by
        rw [← hr24]
        ring
      _ ≤ (1 / 100 : ℝ) * C₀ * D * (N : ℝ) := by
        gcongr

  -- Pointwise Chen switching-sieve inequality on R
  let d₁ : ℕ → ℕ := fun m => (m.primeFactors.filter (fun q => q ^ 3 ≤ N)).card
  have hPointwise : ∀ p ∈ R,
      (1 : ℝ) - (1 / 2 : ℝ) * (d₁ (N - p) : ℝ) -
        (if p ∈ SqBad then (2 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if p ∈ T₃ then (1 : ℝ) else 0) ≤
        (if p ∈ S then (1 : ℝ) else 0) := by
    intro p hpR
    obtain ⟨hpRange, hpPrime, hLo, hHi, hm1, hRough⟩ := Finset.mem_filter.mp hpR
    let m : ℕ := N - p
    have hm_le_N : m ≤ N := Nat.sub_le N p
    by_cases hsf : Squarefree m
    · have hNotSq : p ∉ SqBad := by
        simp [SqBad, hpR, m, hsf]
      have hProd : ∏ q ∈ m.primeFactors, q = m :=
        Nat.prod_primeFactors_of_squarefree hsf
      by_cases hcard2 : m.primeFactors.card ≤ 2
      · -- m has 1 or 2 prime factors, so p ∈ S
        have hpS : p ∈ S := by
          refine Finset.mem_filter.mpr ⟨hpRange, hpPrime, hLo, hHi, ?_⟩
          have hcard_ne0 : m.primeFactors.card ≠ 0 := by
            intro h0
            rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hProd
            omega
          rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 by omega) with hc1 | hc2
          · obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hc1
            have hqMem : q ∈ m.primeFactors := by
              rw [hqEq]
              exact Finset.mem_singleton_self q
            have hqPrime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqMem
            rw [hqEq, Finset.prod_singleton] at hProd
            dsimp [m] at hProd
            rw [← hProd]
            exact Or.inl hqPrime
          · obtain ⟨a, b, hab, habEq⟩ := Finset.card_eq_two.mp hc2
            have haPrime : Nat.Prime a :=
              Nat.prime_of_mem_primeFactors (by rw [habEq]; exact Finset.mem_insert_self a {b})
            have hbPrime : Nat.Prime b :=
              Nat.prime_of_mem_primeFactors
                (by rw [habEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            rw [habEq, Finset.prod_pair hab] at hProd
            right
            have hminPrime : m.minFac.Prime := Nat.minFac_prime (by omega)
            refine ⟨hminPrime, ?_, hRough⟩
            have hdvd_ab : m.minFac ∣ a * b := hProd ▸ Nat.minFac_dvd m
            rcases hminPrime.dvd_mul.mp hdvd_ab with hda | hdb
            · have hm_eq : m.minFac = a := (Nat.prime_dvd_prime_iff_eq hminPrime haPrime).mp hda
              have hdiv : (N - p) / (N - p).minFac = b := by
                change m / m.minFac = b
                have h1 : m / a = b := by
                  rw [← hProd]
                  exact Nat.mul_div_cancel_left b haPrime.pos
                rw [hm_eq]
                exact h1
              rw [hdiv]
              exact hbPrime
            · have hm_eq : m.minFac = b := (Nat.prime_dvd_prime_iff_eq hminPrime hbPrime).mp hdb
              have hdiv : (N - p) / (N - p).minFac = a := by
                change m / m.minFac = a
                have h1 : m / b = a := by
                  rw [← hProd, mul_comm a b]
                  exact Nat.mul_div_cancel_left a hbPrime.pos
                rw [hm_eq]
                exact h1
              rw [hdiv]
              exact haPrime
        have hd_nn : (0 : ℝ) ≤ (d₁ m : ℝ) := Nat.cast_nonneg _
        have ht_nn : (0 : ℝ) ≤ (if p ∈ T₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        simp only [hNotSq, hpS, ite_false, ite_true]
        linarith
      · -- m.primeFactors.card ≥ 3: apply degree bound 2 * card ≤ 5 + d₁ m
        have hcard3 : 3 ≤ m.primeFactors.card := by omega
        let deg : ℕ → ℕ := fun q => if q ^ 3 ≤ N then 1 else 2
        have hdeg_pow : ∀ q ∈ m.primeFactors, (N + 1) ^ deg q ≤ q ^ 6 := by
          intro q hq
          have hqPrime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
          have hqDvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
          have hminLe : m.minFac ≤ q := Nat.minFac_le_of_dvd hqPrime.two_le hqDvd
          have hq6 : N + 1 ≤ q ^ 6 :=
            (Nat.succ_le_of_lt hRough).trans (Nat.pow_le_pow_left hminLe 6)
          dsimp [deg]
          split_ifs with hq3
          · simpa using hq6
          · have hq3' : N + 1 ≤ q ^ 3 := by omega
            calc
              (N + 1) ^ 2 ≤ (q ^ 3) ^ 2 := Nat.pow_le_pow_left hq3' 2
              _ = q ^ 6 := by ring
        have hprod_deg : (N + 1) ^ (∑ q ∈ m.primeFactors, deg q) < (N + 1) ^ 6 := by
          calc
            (N + 1) ^ (∑ q ∈ m.primeFactors, deg q)
                = ∏ q ∈ m.primeFactors, (N + 1) ^ deg q := (Finset.prod_pow_eq_pow_sum _ _ _).symm
            _ ≤ ∏ q ∈ m.primeFactors, q ^ 6 := Finset.prod_le_prod' hdeg_pow
            _ = (∏ q ∈ m.primeFactors, q) ^ 6 := Finset.prod_pow _ 6 _
            _ = m ^ 6 := by rw [hProd]
            _ ≤ N ^ 6 := Nat.pow_le_pow_left hm_le_N 6
            _ < (N + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by decide)
        have hsum_deg_le5 : (∑ q ∈ m.primeFactors, deg q) ≤ 5 := by
          have hlt6 := (Nat.pow_lt_pow_iff_right (by omega : 1 < N + 1)).mp hprod_deg
          omega
        have hdeg_id : (∑ q ∈ m.primeFactors, deg q) + d₁ m = 2 * m.primeFactors.card := by
          have hpt : ∀ q : ℕ, deg q + (if q ^ 3 ≤ N then 1 else 0) = 2 := by
            intro q
            dsimp [deg]
            split_ifs <;> omega
          calc
            (∑ q ∈ m.primeFactors, deg q) + d₁ m
                = (∑ q ∈ m.primeFactors, deg q) +
                    ∑ q ∈ m.primeFactors, (if q ^ 3 ≤ N then 1 else 0) := by
                  rw [show d₁ m = ∑ q ∈ m.primeFactors, (if q ^ 3 ≤ N then 1 else 0) from
                    Finset.card_filter _ _]
            _ = ∑ q ∈ m.primeFactors, (deg q + (if q ^ 3 ≤ N then 1 else 0)) :=
                  (Finset.sum_add_distrib).symm
            _ = ∑ _q ∈ m.primeFactors, 2 := Finset.sum_congr rfl fun q _ => hpt q
            _ = 2 * m.primeFactors.card := by simp [Nat.mul_comm]
        have h2card : 2 * m.primeFactors.card ≤ 5 + d₁ m := by omega
        have hS_nn : (0 : ℝ) ≤ (if p ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        by_cases hd2 : 2 ≤ d₁ m
        · have hd2R : (2 : ℝ) ≤ (d₁ m : ℝ) := by exact_mod_cast hd2
          have ht_nn : (0 : ℝ) ≤ (if p ∈ T₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          simp only [hNotSq, ite_false]
          linarith
        · have hc_eq : m.primeFactors.card = 3 ∧ d₁ m = 1 := by omega
          have hpT₃ : p ∈ T₃ := by
            refine Finset.mem_filter.mpr ⟨hpR, hsf, hc_eq.1, ?_⟩
            change d₁ m ≤ 1
            omega
          have hd1R : (d₁ m : ℝ) = 1 := by exact_mod_cast hc_eq.2
          simp only [hNotSq, hpT₃, ite_false, ite_true]
          linarith
    · -- ¬ Squarefree m: p ∈ SqBad
      have hpSq : p ∈ SqBad := Finset.mem_filter.mpr ⟨hpR, hsf⟩
      have hd_nn : (0 : ℝ) ≤ (d₁ m : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (if p ∈ T₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hS_nn : (0 : ℝ) ≤ (if p ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      simp only [hpSq, ite_true]
      linarith

  -- Swap the divisor sum ∑_{p ∈ R} d₁(N - p) = ∑_{q ∈ Q} |{p ∈ R : q ∣ N - p}|
  have hSwap : (∑ p ∈ R, (d₁ (N - p) : ℝ)) =
      ∑ q ∈ Q, ((R.filter (fun p => q ∣ N - p)).card : ℝ) := by
    have hMemEq : ∀ p ∈ R, (N - p).primeFactors.filter (fun q => q ^ 3 ≤ N) =
        Q.filter (fun q => q ∣ N - p) := by
      intro p hpR
      obtain ⟨_, _, _, _, hm1, hRough⟩ := Finset.mem_filter.mp hpR
      ext q
      simp only [Q, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hqPrime, hqDvd, _⟩, hq3⟩
        have hminLe : (N - p).minFac ≤ q := Nat.minFac_le_of_dvd hqPrime.two_le hqDvd
        have hq6 : N < q ^ 6 := hRough.trans_le (Nat.pow_le_pow_left hminLe 6)
        have hqLe : q ≤ N - p := Nat.le_of_dvd (by omega) hqDvd
        exact ⟨⟨by omega, hqPrime, hq6, hq3⟩, hqDvd⟩
      · rintro ⟨⟨_, hqPrime, _, hq3⟩, hqDvd⟩
        exact ⟨⟨hqPrime, hqDvd, by omega⟩, hq3⟩
    calc
      (∑ p ∈ R, (d₁ (N - p) : ℝ))
          = ∑ p ∈ R, ∑ q ∈ Q, (if q ∣ N - p then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun p hpR => ?_
            dsimp [d₁]
            rw [hMemEq p hpR, Finset.card_filter]
            push_cast
            rfl
      _ = ∑ q ∈ Q, ∑ p ∈ R, (if q ∣ N - p then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ q ∈ Q, ((R.filter (fun p => q ∣ N - p)).card : ℝ) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.card_filter]
            push_cast
            rfl

  -- Bound T₃.card by the ordered prime-triple switched count
  have hTripleBound : (T₃.card : ℝ) ≤
      ∑ q₁ ∈ Q, ∑ q₂ ∈ (Finset.Ioc q₁ (N / q₁)).filter (fun q₂ => Nat.Prime q₂ ∧ N < q₂ ^ 3),
        (((Finset.Ioc q₂ (N / (q₁ * q₂))).filter (fun q₃ =>
          Nat.Prime q₃ ∧ Nat.Prime (N - q₁ * q₂ * q₃) ∧
          N ≤ 4 * (N - q₁ * q₂ * q₃) ∧ 4 * (N - q₁ * q₂ * q₃) ≤ 3 * N)).card : ℝ) := by
    let F₂ := fun q₁ : ℕ => (Finset.Ioc q₁ (N / q₁)).filter (fun q₂ => Nat.Prime q₂ ∧ N < q₂ ^ 3)
    let F₃ := fun (q₁ q₂ : ℕ) => (Finset.Ioc q₂ (N / (q₁ * q₂))).filter (fun q₃ =>
      Nat.Prime q₃ ∧ Nat.Prime (N - q₁ * q₂ * q₃) ∧
      N ≤ 4 * (N - q₁ * q₂ * q₃) ∧ 4 * (N - q₁ * q₂ * q₃) ≤ 3 * N)
    let Triples := Q.sigma (fun q₁ => (F₂ q₁).sigma (fun q₂ => F₃ q₁ q₂))
    let φ : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun t => N - t.1 * t.2.1 * t.2.2
    have hSub : T₃ ⊆ Triples.image φ := by
      intro p hpT₃
      obtain ⟨hpR, hsf, hcard3, hd1_le1⟩ := Finset.mem_filter.mp hpT₃
      obtain ⟨hpRange, hpPrime, hLo, hHi, hm1, hRough⟩ := Finset.mem_filter.mp hpR
      have hpLeN : p ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hpRange)
      let m : ℕ := N - p
      let P := m.primeFactors
      have hP_ne : P.Nonempty := Finset.card_pos.mp (by dsimp [P, m]; omega)
      let q₁ : ℕ := P.min' hP_ne
      have hq₁P : q₁ ∈ P := Finset.min'_mem P hP_ne
      let P₁ := P.erase q₁
      have hP₁_card : P₁.card = 2 := by
        rw [Finset.card_erase_of_mem hq₁P]
        dsimp [P, m]
        omega
      have hP₁_ne : P₁.Nonempty := Finset.card_pos.mp (by omega)
      let q₂ : ℕ := P₁.min' hP₁_ne
      have hq₂P₁ : q₂ ∈ P₁ := Finset.min'_mem P₁ hP₁_ne
      have hq₂P : q₂ ∈ P := Finset.mem_of_mem_erase hq₂P₁
      have hq₁_ne_q₂ : q₁ ≠ q₂ := (Finset.ne_of_mem_erase hq₂P₁).symm
      have hq₁_lt_q₂ : q₁ < q₂ := lt_of_le_of_ne (Finset.min'_le P q₂ hq₂P) hq₁_ne_q₂
      let P₂ := P₁.erase q₂
      have hP₂_card : P₂.card = 1 := by
        rw [Finset.card_erase_of_mem hq₂P₁, hP₁_card]
      obtain ⟨q₃, hP₂_eq⟩ := Finset.card_eq_one.mp hP₂_card
      have hq₃P₂ : q₃ ∈ P₂ := by simp [hP₂_eq]
      have hq₃P₁ : q₃ ∈ P₁ := Finset.mem_of_mem_erase hq₃P₂
      have hq₂_ne_q₃ : q₂ ≠ q₃ := (Finset.ne_of_mem_erase hq₃P₂).symm
      have hq₂_lt_q₃ : q₂ < q₃ := lt_of_le_of_ne (Finset.min'_le P₁ q₃ hq₃P₁) hq₂_ne_q₃
      have hP₁_decomp : P₁ = insert q₂ {q₃} := by
        rw [← Finset.insert_erase hq₂P₁]
        exact congrArg (insert q₂) hP₂_eq
      have hP_decomp : P = insert q₁ (insert q₂ {q₃}) := by
        rw [← Finset.insert_erase hq₁P]
        exact congrArg (insert q₁) hP₁_decomp
      have hq₁_not : q₁ ∉ insert q₂ ({q₃} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega
      have hq₂_not : q₂ ∉ ({q₃} : Finset ℕ) := by simp [hq₂_ne_q₃]
      have hProd : q₁ * q₂ * q₃ = m := by
        have hp0 := Nat.prod_primeFactors_of_squarefree hsf
        change ∏ q ∈ P, q = m at hp0
        rw [hP_decomp, Finset.prod_insert hq₁_not, Finset.prod_insert hq₂_not,
          Finset.prod_singleton, ← mul_assoc] at hp0
        exact hp0
      have hq₁Prime : Nat.Prime q₁ := Nat.prime_of_mem_primeFactors hq₁P
      have hq₂Prime : Nat.Prime q₂ := Nat.prime_of_mem_primeFactors hq₂P
      have hq₃Prime : Nat.Prime q₃ :=
        Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq₃P₁)
      have hq₁6 : N < q₁ ^ 6 :=
        hRough.trans_le (Nat.pow_le_pow_left
          (Nat.minFac_le_of_dvd hq₁Prime.two_le (Nat.dvd_of_mem_primeFactors hq₁P)) 6)
      have hq₁3 : q₁ ^ 3 ≤ N := by
        by_contra! hgt
        have hq₂_gt : N < q₂ ^ 3 := hgt.trans (Nat.pow_lt_pow_left hq₁_lt_q₂ (by decide))
        have hq₃_gt : N < q₃ ^ 3 := hq₂_gt.trans (Nat.pow_lt_pow_left hq₂_lt_q₃ (by decide))
        have hprod3 : (N + 1) ^ 3 ≤ (q₁ * q₂ * q₃) ^ 3 := by
          calc
            (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by ring
            _ ≤ q₁ ^ 3 * q₂ ^ 3 * q₃ ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul hgt hq₂_gt) hq₃_gt
            _ = (q₁ * q₂ * q₃) ^ 3 := by ring
        have hm_le : m ≤ N := Nat.sub_le N p
        have hcontr : (N + 1) ^ 3 ≤ N ^ 3 :=
          hprod3.trans (hProd.symm ▸ Nat.pow_le_pow_left hm_le 3)
        have hlt3 : N ^ 3 < (N + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      have hq₂3 : N < q₂ ^ 3 := by
        by_contra! hle
        have hsub2 : ({q₁, q₂} : Finset ℕ) ⊆ P.filter (fun q => q ^ 3 ≤ N) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact Finset.mem_filter.mpr ⟨hq₁P, hq₁3⟩
          · obtain rfl := Finset.mem_singleton.mp hx2
            exact Finset.mem_filter.mpr ⟨hq₂P, hle⟩
        have hcard_ge2 : 2 ≤ (P.filter (fun q => q ^ 3 ≤ N)).card := by
          calc
            2 = ({q₁, q₂} : Finset ℕ).card := (Finset.card_pair hq₁_ne_q₂).symm
            _ ≤ (P.filter (fun q => q ^ 3 ≤ N)).card := Finset.card_le_card hsub2
        change (P.filter (fun q => q ^ 3 ≤ N)).card ≤ 1 at hd1_le1
        omega
      have hm_le : q₁ * q₂ * q₃ ≤ N := hProd.trans_le (Nat.sub_le N p)
      have hq₁q₂_le : q₁ * q₂ ≤ N := by
        calc
          q₁ * q₂ ≤ q₁ * q₂ * q₃ := Nat.le_mul_of_pos_right _ hq₃Prime.pos
          _ ≤ N := hm_le
      have hq₂_div : q₂ ≤ N / q₁ :=
        (Nat.le_div_iff_mul_le hq₁Prime.pos).mpr (by simpa only [mul_comm] using hq₁q₂_le)
      have hq₃_div : q₃ ≤ N / (q₁ * q₂) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁Prime.pos hq₂Prime.pos)).mpr
          (by simpa only [mul_comm] using hm_le)
      have hq₁LeN : q₁ ≤ N :=
        (Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_primeFactors hq₁P)).trans (Nat.sub_le N p)
      have hCompEq : N - q₁ * q₂ * q₃ = p := by
        rw [hProd]
        dsimp [m]
        omega
      refine Finset.mem_image.mpr ⟨⟨q₁, q₂, q₃⟩, ?_, hCompEq⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hq₁LeN), hq₁Prime, hq₁6, hq₁3⟩, ?_⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hq₁_lt_q₂, hq₂_div⟩, hq₂Prime, hq₂3⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq₂_lt_q₃, hq₃_div⟩,
        hq₃Prime, ?_⟩
      rw [hCompEq]
      exact ⟨hpPrime, hLo, hHi⟩
    have hCardNat : T₃.card ≤ Triples.card :=
      (Finset.card_le_card hSub).trans Finset.card_image_le
    have hCardEq : (Triples.card : ℝ) =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ F₂ q₁, ((F₃ q₁ q₂).card : ℝ) := by
      simp only [Triples, Finset.card_sigma]
      push_cast
      rfl
    exact (show (T₃.card : ℝ) ≤ (Triples.card : ℝ) by exact_mod_cast hCardNat).trans_eq hCardEq

  -- Sum the pointwise inequality over R and combine all three bounds
  have hSumR := Finset.sum_le_sum hPointwise
  have hRS_le : (∑ p ∈ R, (if p ∈ S then (1 : ℝ) else 0)) ≤ (S.card : ℝ) := by
    rw [← Finset.natCast_card_filter]
    exact_mod_cast Finset.card_le_card (show R.filter (fun p => p ∈ S) ⊆ S by
      intro p hp
      exact (Finset.mem_filter.mp hp).2)
  have hSqSum : (∑ p ∈ R, (if p ∈ SqBad then (2 : ℝ) else 0)) = 2 * (SqBad.card : ℝ) := by
    have hfilter : R.filter (fun p => p ∈ SqBad) = SqBad := by
      ext p
      simp only [SqBad, Finset.mem_filter]
      tauto
    calc
      (∑ p ∈ R, (if p ∈ SqBad then (2 : ℝ) else 0))
          = ∑ p ∈ R, (2 : ℝ) * (if p ∈ SqBad then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            split_ifs <;> ring
      _ = 2 * ∑ p ∈ R, (if p ∈ SqBad then (1 : ℝ) else 0) := (Finset.mul_sum _ _ _).symm
      _ = 2 * ((R.filter (fun p => p ∈ SqBad)).card : ℝ) := by
            rw [← Finset.natCast_card_filter]
      _ = 2 * (SqBad.card : ℝ) := by rw [hfilter]
  have hT₃Sum : (∑ p ∈ R, (if p ∈ T₃ then (1 : ℝ) else 0)) = (T₃.card : ℝ) := by
    have hfilter : R.filter (fun p => p ∈ T₃) = T₃ := by
      ext p
      simp only [T₃, Finset.mem_filter]
      tauto
    rw [← Finset.natCast_card_filter, hfilter]

  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    hSwap, hSqSum, hT₃Sum] at hSumR

  have hLin := hN₁ N hN_ge1 hEven
  have hSw := hN₂ N hN_ge2 hEven
  let U : ℝ := C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
  have hLinU : (53 / 25 : ℝ) * U ≤
      (R.card : ℝ) - (1 / 2 : ℝ) * ∑ q ∈ Q, ((R.filter (fun p => q ∣ N - p)).card : ℝ) := by
    have hEq : (53 / 25 : ℝ) * U = (53 / 25 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      dsimp [U]
      ring
    rw [hEq]
    exact hLin
  have hSqU : 2 * (SqBad.card : ℝ) ≤ (1 / 100 : ℝ) * U := by
    have hEq : (1 / 100 : ℝ) * U = (1 / 100 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      dsimp [U]
      ring
    rw [hEq]
    exact hSqBudget
  have hT₃U : (T₃.card : ℝ) ≤ (13 / 50 : ℝ) * U := by
    have hEq : (13 / 50 : ℝ) * U = (13 / 50 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      dsimp [U]
      ring
    rw [hEq]
    exact hTripleBound.trans hSw
  have hComb :
      (R.card : ℝ) - (1 / 2 : ℝ) * ∑ q ∈ Q, ((R.filter (fun p => q ∣ N - p)).card : ℝ) -
        2 * (SqBad.card : ℝ) - (1 / 2 : ℝ) * (T₃.card : ℝ) ≤ (S.card : ℝ) :=
    hSumR.trans hRS_le
  have hGoalU : (99 / 50 : ℝ) * U ≤ (S.card : ℝ) := by
    linarith
  have hGoalEq : (99 / 50 : ℝ) * C₀ * D * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 = (99 / 50 : ℝ) * U := by
    dsimp [U]
    ring
  rw [hGoalEq]
  exact hGoalU
