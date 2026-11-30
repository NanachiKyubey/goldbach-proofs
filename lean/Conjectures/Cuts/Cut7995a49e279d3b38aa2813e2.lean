import Mathlib

open MeasureTheory

-- The large-prime cofactor is the core isolated by RickyZhu-ZRQ in PR 4942.
-- Discussion 5787 documents the loss in the full-period square-integral estimate.
-- The half-period translation cancels the mixed parity term where the two masks coincide.
-- child 1 zh: 在半周期的两次弧掩码之和下，同奇偶平方项的联合系数为 o(n)。
-- child 1 en: Bound the same-parity squares against the sum of the two half-period masks by o(n).
-- child 2 zh: 控制两次弧掩码不一致处的奇偶交叉系数，证明其为 o(n)。
-- child 2 en: Bound the mixed parity coefficient supported on the disagreement of the two masks by o(n).

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut7995a49e279d3b38aa2813e2
    (hSame :
  let E : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let root (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
  let height (n : ℕ) := 256 * root n * cutoff n
  let arcs (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ root n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
  let U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let B (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let core (n k : ℕ) : ℝ :=
    ∑ d ∈ k.divisors with B n < d ∧ d ≤ root n ∧ U n < k / d,
      (∑ a ∈ d.divisors with U n < a, (ArithmeticFunction.moebius a : ℝ)) *
        (if n.sqrt < k / d then if Nat.Prime (k / d) then Real.log (↑(k / d) : ℝ) else 0 else 0)
  let band (parity : ℕ → Prop) [DecidablePred parity] (n : ℕ) (t : ℝ) : ℂ :=
    ∑ k ∈ (Finset.range (n + 1)).filter parity, (core n k : ℂ) * E ((k : ℝ) * t)
  let P (n : ℕ) (t : ℝ) := band Even n t
  let O (n : ℕ) (t : ℝ) := band (fun k => ¬ Even k) n t
  let mask (n : ℕ) (t : ℝ) := (arcs n)ᶜ.indicator (fun _ => (1 : ℂ)) t
  let phase (n : ℕ) (t : ℝ) := E (-(n : ℝ) * t)
  let same (n : ℕ) (t : ℝ) :=
    (mask n t + mask n (t + 1 / 2)) * ((P n t)^2 + (O n t)^2) * phase n t
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖∫ t : ℝ in (0 : ℝ)..(1 / 2 : ℝ), same n t‖ ≤ ε * (n : ℝ))
    (hCross :
  let E : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let root (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
  let height (n : ℕ) := 256 * root n * cutoff n
  let arcs (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ root n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
  let U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let B (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let core (n k : ℕ) : ℝ :=
    ∑ d ∈ k.divisors with B n < d ∧ d ≤ root n ∧ U n < k / d,
      (∑ a ∈ d.divisors with U n < a, (ArithmeticFunction.moebius a : ℝ)) *
        (if n.sqrt < k / d then if Nat.Prime (k / d) then Real.log (↑(k / d) : ℝ) else 0 else 0)
  let band (parity : ℕ → Prop) [DecidablePred parity] (n : ℕ) (t : ℝ) : ℂ :=
    ∑ k ∈ (Finset.range (n + 1)).filter parity, (core n k : ℂ) * E ((k : ℝ) * t)
  let P (n : ℕ) (t : ℝ) := band Even n t
  let O (n : ℕ) (t : ℝ) := band (fun k => ¬ Even k) n t
  let mask (n : ℕ) (t : ℝ) := (arcs n)ᶜ.indicator (fun _ => (1 : ℂ)) t
  let phase (n : ℕ) (t : ℝ) := E (-(n : ℝ) * t)
  let cross (n : ℕ) (t : ℝ) :=
    (mask n t - mask n (t + 1 / 2)) * (2 * P n t * O n t) * phase n t
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖∫ t : ℝ in (0 : ℝ)..(1 / 2 : ℝ), cross n t‖ ≤ ε * (n : ℝ)) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℕ → ℝ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)), (↑(x3 x5) : ℂ) * x1 ((↑x5 : ℝ) * x4); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x7 : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt; have x8 : ℕ → ℝ := fun (x8 : ℕ) => (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ); have x9 : ℕ → ℕ := fun (x9 : ℕ) => ⌊(↑x9 : ℝ) ^ (1 / 16 : ℝ)⌋₊; have x10 : ℕ → ℕ := fun (x10 : ℕ) => ⌊(↑x10 : ℝ) ^ (1 / 4 : ℝ)⌋₊; have x11 : ℕ → ℕ := fun (x11 : ℕ) => ⌊(↑x11 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x12 : ℕ → ℕ → ℝ := fun (x12 x13 : ℕ) => ∑ x14 ∈ x13.divisors with x10 x12 < x14 ∧ x14 ≤ x11 x12 ∧ x9 x12 < x13 / x14, (∑ x15 ∈ x14.divisors with x9 x12 < x15, x8 x15) * (x7 : ℕ → ℝ) (x13 / x14); have x13 : ℕ → ℕ → ℝ := fun (x13 x14 : ℕ) => ∑ x15 ∈ x14.divisors with x10 x13 < x15 ∧ x15 ≤ x11 x13 ∧ x9 x13 < x14 / x15, (∑ x16 ∈ x15.divisors with x9 x13 < x16, x8 x16) * if x13.sqrt < x14 / x15 then if Nat.Prime (x14 / x15) then Real.log (↑(x14 / x15) : ℝ) else (0 : ℝ) else (0 : ℝ); have x14 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x14 : ℕ) (x15 x16 : ℕ → ℝ) => ∫ (x17 : ℝ) in (0 : ℝ)..(1 : ℝ), (x6 x14)ᶜ.indicator (fun (x18 : ℝ) => x2 x14 x15 x18 * x2 x14 x16 x18 * x1 (-(↑x14 : ℝ) * x18)) x17; ∀ (x15 : ℝ), (0 : ℝ) < x15 → ∃ (x17 : ℕ), ∀ (x18 : ℕ), x17 ≤ x18 → Even x18 → ‖x14 x18 (x13 x18) (x13 x18)‖ ≤ x15 * (↑x18 : ℝ)) := by
  classical
  let E : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I)
  let root (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let cutoff (n : ℕ) := Nat.log 2 (n + 2) ^ 2
  let height (n : ℕ) := 256 * root n * cutoff n
  let arcs (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ root n ∧ a ≤ q ∧ a.Coprime q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
  let U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
  let B (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let core (n k : ℕ) : ℝ :=
    ∑ d ∈ k.divisors with B n < d ∧ d ≤ root n ∧ U n < k / d,
      (∑ a ∈ d.divisors with U n < a, (ArithmeticFunction.moebius a : ℝ)) *
        (if n.sqrt < k / d then if Nat.Prime (k / d) then Real.log (↑(k / d) : ℝ) else 0 else 0)
  let band (parity : ℕ → Prop) [DecidablePred parity] (n : ℕ) (t : ℝ) : ℂ :=
    ∑ k ∈ (Finset.range (n + 1)).filter parity, (core n k : ℂ) * E ((k : ℝ) * t)
  let P (n : ℕ) (t : ℝ) := band Even n t
  let O (n : ℕ) (t : ℝ) := band (fun k => ¬ Even k) n t
  let mask (n : ℕ) (t : ℝ) := (arcs n)ᶜ.indicator (fun _ => (1 : ℂ)) t
  let phase (n : ℕ) (t : ℝ) := E (-(n : ℝ) * t)
  let same (n : ℕ) (t : ℝ) :=
    (mask n t + mask n (t + 1 / 2)) * ((P n t)^2 + (O n t)^2) * phase n t
  let cross (n : ℕ) (t : ℝ) :=
    (mask n t - mask n (t + 1 / 2)) * (2 * P n t * O n t) * phase n t
  let wave (n : ℕ) (t : ℝ) : ℂ :=
    ∑ k ∈ Finset.range (n + 1), (core n k : ℂ) * E ((k : ℝ) * t)
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖∫ t : ℝ in (0 : ℝ)..(1 / 2 : ℝ), same n t‖ ≤ ε * (n : ℝ) at hSame
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖∫ t : ℝ in (0 : ℝ)..(1 / 2 : ℝ), cross n t‖ ≤ ε * (n : ℝ) at hCross
  change ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ‖∫ t : ℝ in (0 : ℝ)..(1 : ℝ),
      (arcs n)ᶜ.indicator (fun x => wave n x * wave n x * phase n x) t‖ ≤ ε * (n : ℝ)
  have expAdd (u v : ℝ) : E (u + v) = E u * E v := by
    dsimp [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have expHalf (k : ℕ) : E ((k : ℝ) / 2) = (-1 : ℂ)^k := by
    have harg : (↑((2 : ℝ) * Real.pi * ((k : ℝ) / 2)) : ℂ) * Complex.I =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    change Complex.exp _ = _
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have waveAdd (n : ℕ) (t : ℝ) : wave n t = P n t + O n t := by
    exact (Finset.sum_filter_add_sum_filter_not _ (fun k : ℕ => Even k) _).symm
  have waveHalf (n : ℕ) (t : ℝ) : wave n (t + 1 / 2) = P n t - O n t := by
    have he : P n (t + 1/2) = P n t := by
      apply Finset.sum_congr rfl
      intro k hk
      have hp := (Finset.mem_filter.mp hk).2
      rw [show (k : ℝ) * (t + 1 / 2) = (k : ℝ) * t + (k : ℝ) / 2 by ring,
        expAdd, expHalf, hp.neg_one_pow, mul_one]
    have ho : O n (t + 1/2) = -O n t := by
      dsimp [O, band]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hp := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
      rw [show (k : ℝ) * (t + 1 / 2) = (k : ℝ) * t + (k : ℝ) / 2 by ring,
        expAdd, expHalf, hp.neg_one_pow]
      ring
    rw [waveAdd, he, ho, sub_eq_add_neg]
  have phaseHalf (n : ℕ) (hn : Even n) (t : ℝ) : phase n (t + 1 / 2) = phase n t := by
    change E (-(n : ℝ) * (t + 1 / 2)) = E (-(n : ℝ) * t)
    have hinv : E (-((n : ℝ) / 2)) = 1 := by
      have h := expAdd ((n : ℝ) / 2) (-((n : ℝ) / 2))
      rw [add_neg_cancel, expHalf, hn.neg_one_pow, one_mul] at h
      rw [← h]
      simp [E]
    rw [show -(n : ℝ) * (t + 1 / 2) = -(n : ℝ) * t + -((n : ℝ) / 2) by ring,
      expAdd, hinv, mul_one]
  have arcsMeas (n : ℕ) : MeasurableSet (arcs n) := by
    have h : arcs n = ⋃ q : ℕ, ⋃ a : ℕ, ⋃ (_ : 1 ≤ q ∧ q ≤ root n ∧ a ≤ q ∧ a.Coprime q),
        {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))} := by
      ext t
      simp only [arcs, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, a, h1, h2, h3, h4, ht⟩
        exact ⟨q, a, ⟨h1, h2, h3, h4⟩, ht⟩
      · rintro ⟨q, a, ⟨h1, h2, h3, h4⟩, ht⟩
        exact ⟨q, a, h1, h2, h3, h4, ht⟩
    rw [h]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a =>
      MeasurableSet.iUnion fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet
  have phaseContinuous (n : ℕ) : Continuous (phase n) := by dsimp [phase, E]; fun_prop
  have bandContinuous (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : Continuous (band p n) := by
    dsimp [band, E]
    fun_prop
  have evenContinuous (n : ℕ) : Continuous (P n) := bandContinuous Even n
  have oddContinuous (n : ℕ) : Continuous (O n) := bandContinuous (fun k => ¬ Even k) n
  have masked (s : Set ℝ) (hs : MeasurableSet s) (g : ℝ → ℂ) (hg : Continuous g) (a b : ℝ) :
      IntervalIntegrable (fun t => s.indicator (fun _ => (1 : ℂ)) t * g t) volume a b := by
    have h : (fun t => s.indicator (fun _ => (1 : ℂ)) t * g t) = s.indicator g := by
      funext t
      by_cases ht : t ∈ s <;> simp [Set.indicator, ht]
    rw [h]
    exact ⟨(hg.intervalIntegrable a b).1.indicator hs, (hg.intervalIntegrable a b).2.indicator hs⟩
  have maskedHalf (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
      IntervalIntegrable (fun t => mask n (t + 1/2) * g t) volume 0 (1/2) := by
    let T : ℝ → ℝ := fun t => t + 1/2
    have hT : Measurable T := by dsimp [T]; fun_prop
    have hset := (arcsMeas n).compl.preimage hT
    convert masked (T ⁻¹' (arcs n)ᶜ) hset g hg 0 (1/2) using 1
    funext t
    by_cases ht : t + 1/2 ∈ (arcs n)ᶜ
    · have ht' : t ∈ T ⁻¹' (arcs n)ᶜ := ht
      simp only [mask, Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have ht' : t ∉ T ⁻¹' (arcs n)ᶜ := ht
      simp only [mask, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  have sameInt (n : ℕ) : IntervalIntegrable (same n) volume 0 (1/2) := by
    let g : ℝ → ℂ := fun t => ((P n t)^2 + (O n t)^2) * phase n t
    have hg : Continuous g := by dsimp [g]; fun_prop
    have h := (masked (arcs n)ᶜ (arcsMeas n).compl g hg 0 (1/2)).add (maskedHalf n g hg)
    simpa only [same, g, mask, add_mul, mul_assoc] using h
  have crossInt (n : ℕ) : IntervalIntegrable (cross n) volume 0 (1/2) := by
    let g : ℝ → ℂ := fun t => (2 * P n t * O n t) * phase n t
    have hg : Continuous g := by dsimp [g]; fun_prop
    have h := (masked (arcs n)ᶜ (arcsMeas n).compl g hg 0 (1/2)).sub (maskedHalf n g hg)
    simpa only [cross, g, mask, sub_mul, mul_assoc] using h
  have decomp (n : ℕ) (hn : Even n) :
      (∫ t : ℝ in (0 : ℝ)..(1 : ℝ),
        (arcs n)ᶜ.indicator (fun x => wave n x * wave n x * phase n x) t) =
      (∫ t : ℝ in (0 : ℝ)..(1/2 : ℝ), same n t) +
        ∫ t : ℝ in (0 : ℝ)..(1/2 : ℝ), cross n t := by
    let g : ℝ → ℂ := fun t => wave n t * wave n t * phase n t
    let F : ℝ → ℂ := (arcs n)ᶜ.indicator g
    have hcW : Continuous (wave n) := by
      rw [show wave n = fun t => P n t + O n t from funext (waveAdd n)]
      fun_prop
    have hg : Continuous g := by dsimp [g]; fun_prop
    have Fint (a b : ℝ) : IntervalIntegrable F volume a b :=
      ⟨(hg.intervalIntegrable a b).1.indicator (arcsMeas n).compl,
        (hg.intervalIntegrable a b).2.indicator (arcsMeas n).compl⟩
    let shiftF : ℝ → ℂ := fun t => F (t + 1/2)
    have translate : (∫ t in (0 : ℝ)..(1/2 : ℝ), shiftF t) =
        ∫ t in (1/2 : ℝ)..(1 : ℝ), F t := by
      dsimp only [shiftF]
      rw [intervalIntegral.integral_comp_add_right,
        zero_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num]
    have shiftInt : IntervalIntegrable shiftF volume 0 (1/2) := by
      simpa only [shiftF, sub_self, show (1 : ℝ) - 1/2 = 1/2 by norm_num] using
        (Fint (1/2) 1).comp_add_right (1/2)
    have pt (t : ℝ) : F t + shiftF t = same n t + cross n t := by
      have hF (x : ℝ) : F x = mask n x * g x := by
        by_cases hx : x ∈ (arcs n)ᶜ
        · simp only [F, mask, Set.indicator_of_mem hx, one_mul]
        · simp only [F, mask, Set.indicator_of_notMem hx, zero_mul]
      rw [show shiftF t = F (t + 1/2) by rfl, hF, hF]
      dsimp only [g, same, cross]
      rw [waveAdd n t, waveHalf n t, phaseHalf n hn t]
      ring
    change (∫ t in (0 : ℝ)..(1 : ℝ), F t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (Fint 0 (1/2)) (Fint (1/2) 1),
      ← translate, ← intervalIntegral.integral_add (Fint 0 (1/2)) shiftInt,
      ← intervalIntegral.integral_add (sameInt n) (crossInt n)]
    exact intervalIntegral.integral_congr (fun t _ => pt t)
  intro ε hε
  have hh : 0 < ε / 2 := by positivity
  obtain ⟨N₁, b₁⟩ := hSame (ε / 2) hh
  obtain ⟨N₂, b₂⟩ := hCross (ε / 2) hh
  refine ⟨max N₁ N₂, fun n hN hn => ?_⟩
  rw [decomp n hn]
  refine (norm_add_le _ _).trans ?_
  have hb₁ := b₁ n ((le_max_left _ _).trans hN) hn
  have hb₂ := b₂ n ((le_max_right _ _).trans hN) hn
  linarith only [hb₁, hb₂]
