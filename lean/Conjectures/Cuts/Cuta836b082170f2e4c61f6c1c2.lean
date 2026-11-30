import Mathlib

open Finset

-- child 1 zh: 在每个选定既约有理点，控制六次方已超过 N、且不超过 N 的三分之二次幂的中段除数和。
-- child 1 en: Bound the intermediate divisor part pointwise at each selected reduced rational, through the two-thirds cutoff.
-- child 2 zh: 将剩余除数和按短余因子重排后，在选定素分母上证明平方均值上界。
-- child 2 en: Bound the mean square of the remaining sum after reindexing by its short cofactors.

theorem Conjectures.Cuts.Cuta836b082170f2e4c61f6c1c2
    (hShort :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let part := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
        ((∑ d ∈ m.divisors.filter (fun d => d ≤ D N ∧ ¬ d ^ 6 ≤ N), w d : ℝ) : ℂ) * E m x
      ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N →
        ∀ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2),
        ∀ r : ℕ, r < q → r.Coprime q → ‖part N ((r : ℝ) / q)‖ ≤ (N : ℝ) ^ (17 / 24 : ℝ))
    (hLong :
      let E := fun (m : ℕ) (x : ℝ) => Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let tail := fun (N : ℕ) (x : ℝ) => ∑ b ∈ Finset.Icc 1 ((N - 1) / (D N + 1)),
        ∑ d ∈ Finset.Icc (D N + 1) ((N - 1) / b), (w d : ℂ) * E (d * b) x
      ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, Nat.Prime q → a q < q ∧ (a q).Coprime q) →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2),
          ‖tail N ((a q : ℝ) / q)‖ ^ 2) ≤ (N : ℝ) ^ (23 / 12 + δ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * ↑x1 * x2) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑(ArithmeticFunction.moebius x2) * Real.log ↑x2; have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range x3, ↑(∑ x6 ∈ x5.divisors with ¬x6 ^ (6 : ℕ) ≤ x3, x2 x6) * x1 x5 x4; ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℕ), ∀ x7 ≥ x6, (2 : ℕ) ≤ x7 → ∀ (x10 : ℕ → ℕ), (∀ (x11 : ℕ), Nat.Prime x11 → x10 x11 < x11 ∧ (x10 x11).Coprime x11) → ∑ x12 ∈ Finset.Icc (2 : ℕ) x7.sqrt with Nat.Prime x12 ∧ x7 ≤ (4 : ℕ) * x12 ^ (2 : ℕ), ‖x3 x7 (↑(x10 x12) / ↑x12)‖ ^ (2 : ℕ) ≤ ↑x7 ^ ((23 / 12 : ℝ) + x4)) := by
  classical
  have hReindex (N D : ℕ) (w : ℕ → ℝ) (E : ℕ → ℂ) (hN : 2 ≤ N) :
      (∑ m ∈ range N, ((∑ d ∈ m.divisors with D < d, w d : ℝ) : ℂ) * E m) =
        ∑ b ∈ Icc 1 ((N - 1) / (D + 1)), ∑ d ∈ Icc (D + 1) ((N - 1) / b),
          (w d : ℂ) * E (d * b) := by
    let K := N - 1
    let divisors := Icc (D + 1) K
    let cofactors := Icc 1 (K / (D + 1))
    have hexpand :
        (∑ m ∈ range N, ((∑ d ∈ m.divisors with D < d, w d : ℝ) : ℂ) * E m) =
          ∑ d ∈ divisors, ∑ m ∈ (range N).filter (fun m => d ∈ m.divisors),
            (w d : ℂ) * E m := by
      calc
        _ = ∑ m ∈ range N, ∑ d ∈ divisors,
            if d ∈ m.divisors then (w d : ℂ) * E m else 0 := by
          apply sum_congr rfl
          intro m hm
          have hset : m.divisors.filter (fun d => D < d) =
              divisors.filter (fun d => d ∈ m.divisors) := by
            ext d
            simp only [divisors, mem_filter, mem_Icc]
            constructor
            · rintro ⟨hd, hD⟩
              obtain ⟨hdvd, hm0⟩ := Nat.mem_divisors.mp hd
              have hdm := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
              have hmN := mem_range.mp hm
              exact ⟨⟨by omega, by dsimp [K]; omega⟩, hd⟩
            · rintro ⟨⟨hd, _⟩, hdiv⟩
              exact ⟨hdiv, by omega⟩
          rw [hset, Complex.ofReal_sum, sum_mul, sum_filter]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro d _
          rw [sum_filter]
    have hcofactor_sum (d : ℕ) (hd : 0 < d) :
        (∑ m ∈ (range N).filter (fun m => d ∈ m.divisors), (w d : ℂ) * E m) =
          ∑ b ∈ Icc 1 (K / d), (w d : ℂ) * E (d * b) := by
      symm
      apply sum_bij (fun b _ => d * b)
      · intro b hb
        obtain ⟨hb1, hbUpper⟩ := mem_Icc.mp hb
        have hprod := (Nat.le_div_iff_mul_le hd).mp hbUpper
        rw [Nat.mul_comm b d] at hprod
        have hpos : 0 < d * b := Nat.mul_pos hd hb1
        exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [K] at hprod; omega),
          Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hpos.ne'⟩⟩
      · intro b _ c _ h
        exact Nat.eq_of_mul_eq_mul_left hd h
      · intro m hm
        obtain ⟨hmN, hmD⟩ := mem_filter.mp hm
        obtain ⟨⟨b, rfl⟩, hm0⟩ := Nat.mem_divisors.mp hmD
        have hb1 : 1 ≤ b := by
          cases b with
          | zero => simp at hm0
          | succ b => omega
        refine ⟨b, mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, rfl⟩
        have hprod := mem_range.mp hmN
        rw [Nat.mul_comm d b] at hprod
        dsimp [K]
        omega
      · intro b _
        rfl
    have hcofactor_set (d : ℕ) (hd : d ∈ divisors) :
        Icc 1 (K / d) = cofactors.filter (fun b => d * b ≤ K) := by
      have hdD : D + 1 ≤ d := (mem_Icc.mp hd).1
      have hd0 : 0 < d := by omega
      ext b
      simp only [cofactors, mem_Icc, mem_filter]
      constructor
      · rintro ⟨hb1, hb⟩
        have hprod := (Nat.le_div_iff_mul_le hd0).mp hb
        have hbc : b * (D + 1) ≤ K := (Nat.mul_le_mul_left b hdD).trans hprod
        exact ⟨⟨hb1, (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr hbc⟩,
          by simpa only [Nat.mul_comm d b] using hprod⟩
      · rintro ⟨⟨hb1, _⟩, hprod⟩
        exact ⟨hb1, (Nat.le_div_iff_mul_le hd0).mpr (by
          simpa only [Nat.mul_comm b d] using hprod)⟩
    have hdivisor_set (b : ℕ) (hb : b ∈ cofactors) :
        Icc (D + 1) (K / b) = divisors.filter (fun d => d * b ≤ K) := by
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      ext d
      simp only [divisors, mem_Icc, mem_filter]
      constructor
      · rintro ⟨hdD, hd⟩
        have hprod := (Nat.le_div_iff_mul_le hb1).mp hd
        have hdb : d ≤ d * b := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hb1
        exact ⟨⟨hdD, hdb.trans hprod⟩, hprod⟩
      · rintro ⟨⟨hdD, _⟩, hprod⟩
        exact ⟨hdD, (Nat.le_div_iff_mul_le hb1).mpr hprod⟩
    rw [hexpand]
    calc
      _ = ∑ d ∈ divisors, ∑ b ∈ cofactors,
          if d * b ≤ K then (w d : ℂ) * E (d * b) else 0 := by
        apply sum_congr rfl
        intro d hd
        have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
        rw [hcofactor_sum d hd0, hcofactor_set d hd, sum_filter]
      _ = ∑ b ∈ cofactors, ∑ d ∈ divisors,
          if d * b ≤ K then (w d : ℂ) * E (d * b) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro b hb
        rw [hdivisor_set b hb, sum_filter]
  intro E w total η hη
  let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
  let short := fun (N : ℕ) (x : ℝ) => ∑ m ∈ range N,
    ((∑ d ∈ m.divisors.filter (fun d => d ≤ D N ∧ ¬ d ^ 6 ≤ N), w d : ℝ) : ℂ) * E m x
  let long := fun (N : ℕ) (x : ℝ) => ∑ b ∈ Icc 1 ((N - 1) / (D N + 1)),
    ∑ d ∈ Icc (D N + 1) ((N - 1) / b), (w d : ℂ) * E (d * b) x
  have hLargeImpliesLong {N d : ℕ} (hN : 2 ≤ N) (hd : D N < d) : ¬ d ^ 6 ≤ N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hCut : (N : ℝ) ^ (2 / 3 : ℝ) < (d : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hd
    have hRoot : (N : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hPow : ((N : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = (N : ℝ) := by
      calc
        _ = (N : ℝ) ^ ((1 / 6 : ℝ) * ((6 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
        _ = _ := by norm_num
    have h := pow_lt_pow_left₀ (hRoot.trans_lt hCut) (by positivity) (by decide : (6 : ℕ) ≠ 0)
    rw [hPow] at h
    exact not_le_of_gt (by exact_mod_cast h)
  have splitSum (N : ℕ) (x : ℝ) (hN : 2 ≤ N) : short N x + long N x = total N x := by
    have hRe := hReindex N (D N) w (fun m => E m x) hN
    change (∑ m ∈ range N, ((∑ d ∈ m.divisors with D N < d, w d : ℝ) : ℂ) * E m x) =
      long N x at hRe
    rw [← hRe]
    dsimp only [short, total]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    rw [← add_mul, ← Complex.ofReal_add]
    have hFront :
        ((m.divisors.filter (fun d => ¬ d ^ 6 ≤ N)).filter (fun d => d ≤ D N)) =
          m.divisors.filter (fun d => d ≤ D N ∧ ¬ d ^ 6 ≤ N) := by
      ext d
      simp only [mem_filter]
      tauto
    have hBack :
        ((m.divisors.filter (fun d => ¬ d ^ 6 ≤ N)).filter (fun d => ¬ d ≤ D N)) =
          m.divisors.filter (fun d => D N < d) := by
      ext d
      simp only [mem_filter, not_le]
      exact ⟨fun hd => ⟨hd.1.1, hd.2⟩,
        fun hd => ⟨⟨hd.1, not_le.mp (hLargeImpliesLong hN hd.2)⟩, hd.2⟩⟩
    have hPartition := sum_filter_add_sum_filter_not
      (s := m.divisors.filter (fun d => ¬ d ^ 6 ≤ N)) (p := fun d => d ≤ D N) w
    rw [hFront, hBack] at hPartition
    rw [hPartition]
  obtain ⟨T₁, H₁⟩ := hShort
  obtain ⟨T₂, H₂⟩ := hLong (η/2) (by linarith)
  have grow := (tendsto_rpow_atTop (show 0 < η/2 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T₃, H₃⟩ := Filter.eventually_atTop.mp (grow.eventually_ge_atTop 4)
  refine ⟨max (max T₁ T₂) T₃, ?_⟩
  intro N hTN hN a ha
  let Q := (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)
  let x := fun q : ℕ => (a q : ℝ)/(q : ℝ)
  change (∑ q ∈ Q, ‖total N (x q)‖^2) ≤ _
  have hn : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hone : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hcard : Q.card ≤ N.sqrt := by
    have hc := Finset.card_le_card (Finset.filter_subset
      (fun q : ℕ => Nat.Prime q ∧ N ≤ 4*q^2) (Finset.Icc 2 N.sqrt))
    change Q.card ≤ (Finset.Icc 2 N.sqrt).card at hc
    rw [Nat.card_Icc] at hc
    omega
  have hQr : (Q.card : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (show (Q.card : ℝ) ≤ (N.sqrt : ℝ) by exact_mod_cast hcard).trans Real.nat_sqrt_le_real_sqrt
  have hSmall : (∑ q ∈ Q, ‖short N (x q)‖^2) ≤ (N:ℝ)^(23/12 : ℝ) := by
    calc
      _ ≤ ∑ _q ∈ Q, ((N:ℝ)^(17/24 : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro q hq
        have hp : Nat.Prime q := (Finset.mem_filter.mp hq).2.1
        exact pow_le_pow_left₀ (norm_nonneg _) (H₁ N (by omega) hN q hq (a q) (ha q hp).1 (ha q hp).2) 2
      _ = (Q.card : ℝ) * ((N:ℝ)^(17/24 : ℝ))^2 := by simp
      _ ≤ (N:ℝ)^(1/2 : ℝ) * ((N:ℝ)^(17/24 : ℝ))^2 :=
        mul_le_mul_of_nonneg_right hQr (sq_nonneg _)
      _ = _ := by
        rw [sq, ← Real.rpow_add hn, ← Real.rpow_add hn]
        norm_num
  have hLarge : (∑ q ∈ Q, ‖long N (x q)‖^2) ≤ (N:ℝ)^(23/12+η/2) :=
    H₂ N (by omega) hN a ha
  have hTerm (q : ℕ) : ‖total N (x q)‖^2 ≤ 2 * ‖short N (x q)‖^2 + 2 * ‖long N (x q)‖^2 := by
    have htriangle := norm_add_le (short N (x q)) (long N (x q))
    rw [splitSum N (x q) hN] at htriangle
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
    nlinarith only [hsquare, sq_nonneg (‖short N (x q)‖ - ‖long N (x q)‖)]
  have hMono : (N:ℝ)^(23/12:ℝ) ≤ (N:ℝ)^(23/12+η/2) :=
    Real.rpow_le_rpow_of_exponent_le hone (by linarith)
  have hFour : (4:ℝ) ≤ (N:ℝ)^(η/2) := H₃ N (by omega)
  calc
    _ ≤ ∑ q ∈ Q, (2 * ‖short N (x q)‖^2 + 2 * ‖long N (x q)‖^2) :=
      Finset.sum_le_sum fun q _ => hTerm q
    _ = 2 * (∑ q ∈ Q, ‖short N (x q)‖^2) + 2 * (∑ q ∈ Q, ‖long N (x q)‖^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 * (N:ℝ)^(23/12+η/2) := by linarith only [hSmall, hLarge, hMono]
    _ ≤ (N:ℝ)^(η/2) * (N:ℝ)^(23/12+η/2) :=
      mul_le_mul_of_nonneg_right hFour (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
