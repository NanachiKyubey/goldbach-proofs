import Mathlib

open Finset Filter

-- child 1 zh: 对短余因子和的中心化剩余类系数，证明素分母带上的对角能量至多 N^(3/2+ε)。
-- child 1 en: Bound the centered residue diagonal over the prime band by N^(3/2+epsilon).
-- child 2 zh: 对每个素分母独立选定既约分子，证明带相位的非对角项实部之和至多 N^(23/12+ε)。
-- child 2 en: Bound the signed real off-diagonal sum by N^(23/12+epsilon), uniformly over the independently selected reduced numerators.

theorem Conjectures.Cuts.Cutcb411d64dfa1db880a062491
    (hDiagonal :
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let c := fun (N m : ℕ) =>
        ((∑ d ∈ m.divisors.filter (fun d => D N < d), w d : ℝ) : ℂ)
      let center := fun (N q r : ℕ) =>
        (∑ m ∈ (Finset.range N).filter (fun (m : ℕ) => Nat.mod m q = r), c N m) -
          (∑ m ∈ Finset.range N, c N m) / (q : ℂ)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2),
          ∑ r ∈ Finset.range q, ‖center N q r‖ ^ 2) ≤ (N : ℝ) ^ (3 / 2 + ε))
    (hOffDiagonal :
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let c := fun (N m : ℕ) =>
        ((∑ d ∈ m.divisors.filter (fun d => D N < d), w d : ℝ) : ℂ)
      let center := fun (N q r : ℕ) =>
        (∑ m ∈ (Finset.range N).filter (fun (m : ℕ) => Nat.mod m q = r), c N m) -
          (∑ m ∈ Finset.range N, c N m) / (q : ℂ)
      let z := fun (q r : ℕ) =>
        Complex.exp (((2 * Real.pi * ((1 : ℕ) : ℝ) * ((r : ℝ) / q) : ℝ) : ℂ) * Complex.I)
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N ≥ T, 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, Nat.Prime q → a q < q ∧ (a q).Coprime q) →
        (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2),
          (∑ r ∈ Finset.range q, ∑ s ∈ (Finset.range q).erase r,
            star (center N q r * z q (a q) ^ r) *
              (center N q s * z q (a q) ^ s)).re) ≤ (N : ℝ) ^ (23 / 12 + ε)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x1 : ℝ) * x2) : ℂ) * Complex.I); have x2 : ℕ → ℝ := fun (x2 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x2) : ℝ) * Real.log (↑x2 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => ⌊(↑x3 : ℝ) ^ (2 / 3 : ℝ)⌋₊; have x4 : ℕ → ℝ → ℂ := fun (x4 : ℕ) (x5 : ℝ) => ∑ x6 ∈ Finset.Icc (1 : ℕ) ((x4 - (1 : ℕ)) / (x3 x4 + (1 : ℕ))), ∑ x7 ∈ Finset.Icc (x3 x4 + (1 : ℕ)) ((x4 - (1 : ℕ)) / x6), (↑(x2 x7) : ℂ) * x1 (x7 * x6) x5; ∀ (x5 : ℝ), (0 : ℝ) < x5 → ∃ (x7 : ℕ), ∀ x8 ≥ x7, (2 : ℕ) ≤ x8 → ∀ (x11 : ℕ → ℕ), (∀ (x12 : ℕ), Nat.Prime x12 → x11 x12 < x12 ∧ (x11 x12).Coprime x12) → ∑ x13 ∈ Finset.Icc (2 : ℕ) x8.sqrt with Nat.Prime x13 ∧ x8 ≤ (4 : ℕ) * x13 ^ (2 : ℕ), ‖x4 x8 ((↑(x11 x13) : ℝ) / (↑x13 : ℝ))‖ ^ (2 : ℕ) ≤ (↑x8 : ℝ) ^ ((23 / 12 : ℝ) + x5)) := by
  have hIdentity :
      let E := fun (m : ℕ) (x : ℝ) =>
        Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
      let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
      let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
      let tail := fun (N : ℕ) (x : ℝ) => ∑ b ∈ Icc 1 ((N - 1) / (D N + 1)),
        ∑ d ∈ Icc (D N + 1) ((N - 1) / b), (w d : ℂ) * E (d * b) x
      let c := fun N m : ℕ =>
        ((∑ d ∈ m.divisors.filter (fun d => D N < d), w d : ℝ) : ℂ)
      let residue := fun N q r : ℕ => ∑ m ∈ (range N).filter (fun m => Nat.mod m q = r), c N m
      let centered := fun N q r : ℕ => residue N q r - (∑ m ∈ range N, c N m) / (q : ℂ)
      let off := fun (N q : ℕ) (z : ℂ) =>
        (∑ r ∈ range q, ∑ s ∈ (range q).erase r,
          star (centered N q r * z ^ r) * (centered N q s * z ^ s)).re
      ∀ {N q a : ℕ}, 2 ≤ N → 1 < q → a.Coprime q →
        ‖tail N ((a : ℝ) / q)‖ ^ 2 =
          (∑ r ∈ range q, ‖centered N q r‖ ^ 2) + off N q (E 1 ((a : ℝ) / q)) := by
    classical
    intro E w D tail c residue centered off N q a hN hq ha
    have hReindex : ∀ (N D : ℕ) (w : ℕ → ℝ) (E : ℕ → ℂ), 2 ≤ N →
        (∑ m ∈ range N, ((∑ d ∈ m.divisors with D < d, w d : ℝ) : ℂ) * E m) =
          ∑ b ∈ Icc 1 ((N - 1) / (D + 1)), ∑ d ∈ Icc (D + 1) ((N - 1) / b),
            (w d : ℂ) * E (d * b) := by
      intro N D w E hN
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
    have hNorm : ∀ (S : Finset ℕ) (f : ℕ → ℂ),
        ‖∑ r ∈ S, f r‖ ^ 2 =
          (∑ r ∈ S, ‖f r‖ ^ 2) +
            (∑ r ∈ S, ∑ s ∈ S.erase r, star (f r) * f s).re := by
      intro S f
      have hexpand :
          ((‖∑ r ∈ S, f r‖ ^ 2 : ℝ) : ℂ) =
            ∑ r ∈ S, ∑ s ∈ S, star (f r) * f s := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum, sum_mul_sum]
        rfl
      have hsplit :
          (∑ r ∈ S, ∑ s ∈ S, star (f r) * f s) =
            (∑ r ∈ S, star (f r) * f r) + ∑ r ∈ S, ∑ s ∈ S.erase r, star (f r) * f s := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro r hr
        rw [add_comm]
        exact (sum_erase_add _ _ hr).symm
      have hdiag :
          (∑ r ∈ S, star (f r) * f r) = ((∑ r ∈ S, ‖f r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro r _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        rfl
      have hfull := congrArg Complex.re (hexpand.trans hsplit)
      rw [hdiag] at hfull
      simpa only [Complex.ofReal_re, Complex.add_re] using hfull
    let x : ℝ := (a : ℝ) / q
    let z := E 1 x
    have hPhase (m : ℕ) : E m x = z ^ m := by
      dsimp [z, E]
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    have hSum : tail N x = ∑ m ∈ range N, c N m * z ^ m := by
      calc
        _ = ∑ m ∈ range N, c N m * E m x :=
          (hReindex N (D N) w (fun m => E m x) hN).symm
        _ = _ := sum_congr rfl (fun m _ => by rw [hPhase])
    have hRoot : IsPrimitiveRoot z q := by
      dsimp [z, E, x]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * 1 * ((a : ℂ) / q) * Complex.I =
        2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / q) by ring]
      exact Complex.isPrimitiveRoot_exp_of_coprime a q (by omega) ha
    have hUnit : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hq0 : 0 < q := by omega
    have hzq : z ^ q = 1 := hRoot.pow_eq_one
    have hzSum : (∑ r ∈ range q, z ^ r) = 0 := by
      have hgeom := geom_sum_mul z q
      rw [hzq, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hRoot.ne_one hq))
    have hGroup :
        (∑ r ∈ range q, residue N q r * z ^ r) =
          ∑ m ∈ range N, c N m * z ^ m := by
      calc
        _ = ∑ r ∈ range q, ∑ m ∈ (range N).filter (fun m => Nat.mod m q = r),
            c N m * z ^ (Nat.mod m q) := by
          apply sum_congr rfl
          intro r _
          dsimp only [residue]
          rw [sum_mul]
          apply sum_congr rfl
          intro m hm
          rw [(mem_filter.mp hm).2]
        _ = ∑ m ∈ range N, c N m * z ^ (Nat.mod m q) :=
          sum_fiberwise_of_maps_to (fun m _ => mem_range.mpr (Nat.mod_lt m hq0)) _
        _ = _ := by
          apply sum_congr rfl
          intro m _
          have hpow : z ^ m = z ^ Nat.mod m q := by
            conv_lhs => rw [← Nat.mod_add_div m q, pow_add, pow_mul, hzq, one_pow, mul_one]
            rfl
          rw [hpow]
    have hCentered :
        (∑ m ∈ range N, c N m * z ^ m) =
          ∑ r ∈ range q, centered N q r * z ^ r := by
      calc
        _ = ∑ r ∈ range q, residue N q r * z ^ r := hGroup.symm
        _ = _ := by
          simp only [centered, sub_mul, sum_sub_distrib, ← mul_sum, hzSum, mul_zero, sub_zero]
    change ‖tail N x‖ ^ 2 = (∑ r ∈ range q, ‖centered N q r‖ ^ 2) + off N q z
    rw [hSum, hCentered, hNorm]
    simp only [off, norm_mul, norm_pow, hUnit, one_pow, mul_one]
  dsimp only
  intro δ hδ
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨Td, hd⟩ := hDiagonal (δ / 2) hhalf
  obtain ⟨To, ho⟩ := hOffDiagonal (δ / 2) hhalf
  have hGrow : Tendsto (fun N : ℕ => (N : ℝ) ^ (δ / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Tg, hg⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop (2 : ℝ))
  refine ⟨max (max Td To) Tg, ?_⟩
  intro N hT hN a ha
  let E := fun (m : ℕ) (x : ℝ) =>
    Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I)
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  let D := fun N : ℕ => ⌊(N : ℝ) ^ (2 / 3 : ℝ)⌋₊
  let tail := fun (N : ℕ) (x : ℝ) => ∑ b ∈ Icc 1 ((N - 1) / (D N + 1)),
    ∑ d ∈ Icc (D N + 1) ((N - 1) / b), (w d : ℂ) * E (d * b) x
  let c := fun N m : ℕ =>
    ((∑ d ∈ m.divisors.filter (fun d => D N < d), w d : ℝ) : ℂ)
  let residue := fun N q r : ℕ => ∑ m ∈ (range N).filter (fun m => Nat.mod m q = r), c N m
  let centered := fun N q r : ℕ => residue N q r - (∑ m ∈ range N, c N m) / (q : ℂ)
  let off := fun (N q : ℕ) (z : ℂ) =>
    (∑ r ∈ range q, ∑ s ∈ (range q).erase r,
      star (centered N q r * z ^ r) * (centered N q s * z ^ s)).re
  let Q := (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4 * q ^ 2)
  let z := fun q : ℕ =>
    Complex.exp (((2 * Real.pi * ((1 : ℕ) : ℝ) * ((a q : ℝ) / q) : ℝ) : ℂ) * Complex.I)
  let diagonal := fun q : ℕ => ∑ r ∈ Finset.range q, ‖centered N q r‖ ^ 2
  let offDiagonal := fun q : ℕ => off N q (z q)
  have hdiag : (∑ q ∈ Q, diagonal q) ≤ (N : ℝ) ^ (3 / 2 + δ / 2) :=
    hd N (by omega) hN
  have hoff : (∑ q ∈ Q, offDiagonal q) ≤ (N : ℝ) ^ (23 / 12 + δ / 2) :=
    ho N (by omega) hN a ha
  have hsum :
      (∑ q ∈ Q, ‖tail N ((a q : ℝ) / q)‖ ^ 2) =
        (∑ q ∈ Q, diagonal q) + (∑ q ∈ Q, offDiagonal q) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hqData := Finset.mem_filter.mp hq
    have hq₂ := (Finset.mem_Icc.mp hqData.1).1
    exact hIdentity (N := N) (q := q) (a := a q) hN (by omega) (ha q hqData.2.1).2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hpower : (N : ℝ) ^ (3 / 2 + δ / 2) ≤ (N : ℝ) ^ (23 / 12 + δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hscale : (2 : ℝ) ≤ (N : ℝ) ^ (δ / 2 : ℝ) := hg N (by omega)
  change (∑ q ∈ Q, ‖tail N ((a q : ℝ) / q)‖ ^ 2) ≤ _
  calc
    _ = (∑ q ∈ Q, diagonal q) + (∑ q ∈ Q, offDiagonal q) := hsum
    _ ≤ (N : ℝ) ^ (3 / 2 + δ / 2) + (N : ℝ) ^ (23 / 12 + δ / 2) := by
      linarith only [hdiag, hoff]
    _ ≤ (2 : ℝ) * (N : ℝ) ^ (23 / 12 + δ / 2) := by linarith only [hpower]
    _ ≤ (N : ℝ) ^ (δ / 2 : ℝ) * (N : ℝ) ^ (23 / 12 + δ / 2) :=
      mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hN₀.le _)
    _ = _ := by
      rw [← Real.rpow_add hN₀]
      congr 1
      ring
