import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi

-- Cut of L-goldbach-cut-c9633939e320379822103498 (the strip increment of the centered
-- triangle sum under the Riemann Hypothesis). The frozen statement follows from the two
-- closed premises below, plus one verified community module used inside the reduction:
--   Conjectures.Goldbach.ZetaTruncatedExplicitPsi, which supplies the truncated explicit
--   formula for the first Riesz sum R(X) = sum over n in [1, X] of (X - n) times
--   von Mangoldt n, with error at most 2 X^2 (log T + 5) / T + 4 X at cutoff T.
-- The exact algebra used here: with psi(y) = sum of von Mangoldt up to y and E(y) = psi(y) - y,
-- the frozen summand S(X) satisfies the identity
--   S(X) = V(X) - R(X) + D(X),
-- where V(X) = sum over a in [1, X] of Lambda(a) * E(X - a), R(X) is the first Riesz sum and
-- D(X) = sum over a in [1, X] of (X - a) = X(X-1)/2. Hence the strip increment is
--   S(N) - S(A) = (V(N) - V(A)) - (R(N) - R(A)) + (D(N) - D(A)),
-- and the Riesz piece is evaluated by the verified module at the common cutoff T = N^2,
-- leaving the explicit truncated zero carrier Z(N) - Z(A), split into a low band (imaginary
-- part at most N) and a high band (between N and N^2). Child 1 asks that the V-increment
-- cancels the low-band carrier (the dyadic frequency band cancellation suggested by the route
-- brief); child 2 is the standard high-band tail bound.
-- Sources: Goldston and Yang, arXiv 1601.06902; Fujii's summatory formula for the Goldbach
-- convolution; the verified module builds on the Schoenfeld-style kernel of
-- A. V. Sutherland and J. Sundstrom.

-- child 1 zh: 低频相消前提（黎曼猜想下）：条带增量的 Λ 加权部分减去 (N - 2^k)/2 后，与虚部
-- 不超过 N 的非平凡零点的截断和相消到 C 倍 N log N 的平方以内。
-- child 1 en: Low-band cancellation premise (conditional on the Riemann Hypothesis): the
-- Lambda-weighted part of the strip increment, minus (N - 2^k)/2, cancels the truncated sum
-- over nontrivial zeros with imaginary part at most N up to C times N times log N squared.
-- child 2 zh: 高频零点尾部前提（无条件）：虚部介于 N 与 N 的平方之间的非平凡零点的同一截断和
-- 不超过 C 倍 N log N 的平方。
-- child 2 en: High-band zero tail premise (unconditional): the same truncated sum over
-- nontrivial zeros with imaginary part between N and N squared is at most C times N times
-- log N squared.

set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Cut458d31a01ddd46ff992178ec
    (hCancel : ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → (2:ℕ)^k ≤ N → N < (2:ℕ)^(k+1) →
      ∀ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ (N:ℝ) ∧ riemannZeta s = 0) →
        ‖((((∑ a ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (N - a), ArithmeticFunction.vonMangoldt i) -
                ((N - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 ((2:ℕ)^k), ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 ((2:ℕ)^k - a), ArithmeticFunction.vonMangoldt i) -
                (((2:ℕ)^k - a : ℕ):ℝ)))
          - (((N - (2:ℕ)^k : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + ∑ s ∈ Z, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
          (((N:ℝ):ℂ) ^ (s + 1) - (((2:ℕ)^k : ℝ) : ℂ) ^ (s + 1)) / (s * (s + 1)))‖
        ≤ C * (N:ℝ) * (Real.log (N:ℝ))^2)
    (hTail : ∃ C : ℝ, 0 < C ∧ ∀ k N : ℕ, 1 ≤ k → (2:ℕ)^k ≤ N → N < (2:ℕ)^(k+1) →
      ∀ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ (N:ℝ) < |s.im| ∧ |s.im| ≤ (N:ℝ)^2 ∧
          riemannZeta s = 0) →
        ‖∑ s ∈ Z, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
          (((N:ℝ):ℂ) ^ (s + 1) - (((2:ℕ)^k : ℝ) : ℂ) ^ (s + 1)) / (s * (s + 1))‖
        ≤ C * (N:ℝ) * (Real.log (N:ℝ))^2) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1 - (1 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ∑ x3 ∈ Finset.Icc (1 : ℕ) x2, ∑ x4 ∈ Finset.Icc (1 : ℕ) (x2 - x3), x1 x3 * x1 x4; RiemannHypothesis → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∀ (x5 x6 : ℕ), (1 : ℕ) ≤ x5 → (2 : ℕ) ^ x5 ≤ x6 → x6 < (2 : ℕ) ^ (x5 + (1 : ℕ)) → |x2 x6 - x2 ((2 : ℕ) ^ x5)| ≤ x4 * ↑x6 * Real.log ↑x6 ^ (2 : ℕ)) := by
  classical
  obtain ⟨C1, hC1pos, hC1⟩ := hCancel
  obtain ⟨C2, hC2pos, hC2⟩ := hTail
  refine fun _hRH => ⟨C1 + C2 + 26 / (Real.log 2)^2, ?_, fun x5 x6 h5 h6 h6lt => ?_⟩
  · have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq : 0 < (Real.log 2)^2 := sq_pos_of_pos hℓ
    have hd : 0 < (26:ℝ) / (Real.log 2)^2 := div_pos (by norm_num) hsq
    linarith [hC1pos, hC2pos, hd]
  · set A : ℕ := (2:ℕ)^x5 with hAdef
    have hA2 : 2 ≤ A := by
      have h2 : (2:ℕ)^1 ≤ (2:ℕ)^x5 := Nat.pow_le_pow_right (by norm_num) h5
      rw [Nat.pow_one] at h2
      omega
    have hAN : A ≤ x6 := by rw [hAdef]; exact h6
    have hN2 : 2 ≤ x6 := le_trans hA2 hAN
    have hA1 : 1 ≤ A := le_trans (by norm_num) hA2
    have hN1 : 1 ≤ x6 := le_trans (by norm_num) hN2
    -- pair-counting swap: rows of the triangle equal the Riesz weight form
    have swap : ∀ (X : ℕ) (g : ℕ → ℝ),
        ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a), g b
          = ∑ b ∈ Finset.Icc 1 X, ((X - b : ℕ):ℝ) * g b := by
      intro X g
      have hcnt : ∀ b ∈ Finset.Icc 1 X,
          ∑ a ∈ Finset.Icc 1 X, (if a + b ≤ X then (1:ℝ) else 0) = ((X - b : ℕ):ℝ) := by
        intro b hb
        have hsplit : Finset.Icc 1 X =
            Finset.Icc 1 (X - b) ∪ Finset.Icc (X - b + 1) X := by
          ext a
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
        have hdisj : Disjoint (Finset.Icc 1 (X - b)) (Finset.Icc (X - b + 1) X) := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_Icc] at ha1 ha2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ a ∈ Finset.Icc 1 (X - b), (if a + b ≤ X then (1:ℝ) else 0)
            = ((X - b : ℕ):ℝ) := by
          have hcount : ∀ a ∈ Finset.Icc 1 (X - b),
              (if a + b ≤ X then (1:ℝ) else 0) = (1:ℝ) := by
            intro a ha
            simp only [Finset.mem_Icc] at ha
            have hle : a + b ≤ X := by omega
            simp [hle]
          rw [Finset.sum_congr rfl hcount, Finset.sum_const, Nat.card_Icc]
          simp
        have h2 : ∑ a ∈ Finset.Icc (X - b + 1) X, (if a + b ≤ X then (1:ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          simp only [Finset.mem_Icc] at ha
          have hgt : ¬ (a + b ≤ X) := by omega
          simp [hgt]
        rw [h1, h2, add_zero]
      have hstep1 : ∀ a ∈ Finset.Icc 1 X,
          ∑ b ∈ Finset.Icc 1 (X - a), g b
            = ∑ b ∈ Finset.Icc 1 X, (if a + b ≤ X then g b else 0) := by
        intro a ha
        have hcong : ∑ b ∈ Finset.Icc 1 (X - a), (if a + b ≤ X then g b else 0)
            = ∑ b ∈ Finset.Icc 1 (X - a), g b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_Icc] at hb
          have hle : a + b ≤ X := by omega
          simp [hle]
        rw [← hcong]
        refine Finset.sum_subset ?_ ?_
        · intro b hb
          simp only [Finset.mem_Icc] at hb ⊢
          omega
        · intro b hb hnot
          simp only [Finset.mem_Icc] at hb hnot
          have hgt : ¬ (a + b ≤ X) := by omega
          simp [hgt]
      calc ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a), g b
          = ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X, (if a + b ≤ X then g b else 0) :=
            Finset.sum_congr rfl fun a ha => hstep1 a ha
        _ = ∑ b ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X, (if a + b ≤ X then g b else 0) :=
            Finset.sum_comm
        _ = ∑ b ∈ Finset.Icc 1 X, ((X - b : ℕ):ℝ) * g b := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [← hcnt b hb, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha => ?_
            by_cases h : a + b ≤ X
            · simp [h, mul_comm]
            · simp [h]
    -- closed form of the endpoint count D(X) = X(X-1)/2
    have hDD : ∀ X : ℕ, 1 ≤ X →
        ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ) = ((X:ℝ) - 1) * (X:ℝ) / 2 := by
      intro X hX
      have hinj : ∀ a ∈ Finset.Icc 1 X, ∀ b ∈ Finset.Icc 1 X, X - a = X - b → a = b := by
        intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      have himg : (Finset.Icc 1 X).image (fun a => X - a) = Finset.Icc 0 (X - 1) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
          omega
        · intro hj
          refine ⟨X - j, ⟨by omega, by omega⟩, by omega⟩
      have harith : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j:ℝ) = ((m:ℝ) - 1) * (m:ℝ) / 2 := by
        intro m
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      rw [← Finset.sum_image hinj, himg, ← Nat.range_eq_Icc_zero_sub_one X (by omega)]
      exact harith X
    -- master identity: S(X) = V(X) - R(X) + D(X), all in raw sum forms
    have master : ∀ X : ℕ, 1 ≤ X →
        (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1))
          = (∑ a ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (X - a), ArithmeticFunction.vonMangoldt i)
                - ((X - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ) * ArithmeticFunction.vonMangoldt a
            + ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ)) := by
      intro X hX
      have hcard : ∀ y : ℕ, (Finset.Icc 1 y).card = y := by
        intro y
        rw [Nat.card_Icc]
        simp
      have hE : ∀ y : ℕ, ∑ b ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt b - 1)
          = (∑ i ∈ Finset.Icc 1 y, ArithmeticFunction.vonMangoldt i) - ((y : ℕ):ℝ) := by
        intro y
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, Nat.smul_one_eq_cast]
      have hswapR : ∑ a ∈ Finset.Icc 1 X,
          (∑ i ∈ Finset.Icc 1 (X - a), ArithmeticFunction.vonMangoldt i)
            = ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ) * ArithmeticFunction.vonMangoldt a :=
        swap X (fun n => ArithmeticFunction.vonMangoldt n)
      calc ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 (X - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)
          = ∑ a ∈ Finset.Icc 1 X,
              (ArithmeticFunction.vonMangoldt a *
                (∑ b ∈ Finset.Icc 1 (X - a), (ArithmeticFunction.vonMangoldt b - 1))
              - ∑ b ∈ Finset.Icc 1 (X - a), (ArithmeticFunction.vonMangoldt b - 1)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hfac :
                ArithmeticFunction.vonMangoldt a *
                  (∑ b ∈ Finset.Icc 1 (X - a), (ArithmeticFunction.vonMangoldt b - 1))
                - ∑ b ∈ Finset.Icc 1 (X - a), (ArithmeticFunction.vonMangoldt b - 1)
              = (ArithmeticFunction.vonMangoldt a - 1) *
                  (∑ b ∈ Finset.Icc 1 (X - a), (ArithmeticFunction.vonMangoldt b - 1)) := by
              ring
            rw [hfac, Finset.mul_sum]
        _ = ∑ a ∈ Finset.Icc 1 X,
              (ArithmeticFunction.vonMangoldt a *
                ((∑ i ∈ Finset.Icc 1 (X - a), ArithmeticFunction.vonMangoldt i)
                  - ((X - a : ℕ):ℝ))
              - ((∑ i ∈ Finset.Icc 1 (X - a), ArithmeticFunction.vonMangoldt i)
                - ((X - a : ℕ):ℝ))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hE]
        _ = ∑ a ∈ Finset.Icc 1 X,
              ArithmeticFunction.vonMangoldt a *
                ((∑ i ∈ Finset.Icc 1 (X - a), ArithmeticFunction.vonMangoldt i)
                  - ((X - a : ℕ):ℝ))
              - ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ) * ArithmeticFunction.vonMangoldt a
              + ∑ a ∈ Finset.Icc 1 X, ((X - a : ℕ):ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswapR]
            ring
    have hIdN := master x6 hN1
    have hIdA := master A hA1
    -- module instances at the common cutoff T = (x6 : ℝ)^2
    have hNc : (2:ℝ) ≤ (x6:ℝ) := by exact_mod_cast hN2
    have hAc : (2:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA2
    have hNc3 : (3:ℝ) ≤ (x6:ℝ)^2 := by nlinarith [hNc]
    obtain ⟨ZN, hZN, hZNb⟩ :=
      Conjectures.Goldbach.ZetaTruncatedExplicitPsi (x6:ℝ) ((x6:ℝ)^2) hNc hNc3
    obtain ⟨ZA, hZA, hZAb⟩ :=
      Conjectures.Goldbach.ZetaTruncatedExplicitPsi (A:ℝ) ((x6:ℝ)^2) hAc hNc3
    have hZeq : ZN = ZA := Finset.ext fun s => by rw [hZN s, hZA s]
    rw [← hZeq] at hZAb
    rw [Nat.floor_natCast] at hZNb hZAb
    have hcongN : ∑ n ∈ Finset.Icc 1 x6, (↑x6 - ↑n) * ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hle : n ≤ x6 := by omega
      rw [(Nat.cast_sub hle).symm]
    rw [hcongN] at hZNb
    have hcongA : ∑ n ∈ Finset.Icc 1 A, (↑A - ↑n) * ArithmeticFunction.vonMangoldt n
        = ∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hle : n ≤ A := by omega
      rw [(Nat.cast_sub hle).symm]
    rw [hcongA] at hZAb
    -- zero bands and their sums
    set Zlow : Finset ℂ := ZN.filter (fun s => |s.im| ≤ (x6:ℝ)) with hZlow
    set Zhigh : Finset ℂ := ZN.filter (fun s => ¬ (|s.im| ≤ (x6:ℝ))) with hZhigh
    have hZlowcanon : ∀ s : ℂ, s ∈ Zlow ↔
        0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ (x6:ℝ) ∧ riemannZeta s = 0 := by
      intro s
      rw [hZlow, Finset.mem_filter, hZN s]
      constructor
      · rintro ⟨⟨h0, h1, _, hz⟩, hle⟩
        exact ⟨h0, h1, hle, hz⟩
      · rintro ⟨h0, h1, hle, hz⟩
        refine ⟨⟨h0, h1, ?_, hz⟩, hle⟩
        have h1le : (1:ℝ) ≤ (x6:ℝ) := by exact_mod_cast hN1
        have hsqle : (x6:ℝ) ≤ (x6:ℝ)^2 := by nlinarith [h1le]
        exact le_trans hle hsqle
    have hZhighcanon : ∀ s : ℂ, s ∈ Zhigh ↔
        0 < s.re ∧ s.re < 1 ∧ (x6:ℝ) < |s.im| ∧ |s.im| ≤ (x6:ℝ)^2 ∧ riemannZeta s = 0 := by
      intro s
      rw [hZhigh, Finset.mem_filter, hZN s]
      constructor
      · rintro ⟨⟨h0, h1, habs, hz⟩, hgt⟩
        exact ⟨h0, h1, by rwa [not_le] at hgt, habs, hz⟩
      · rintro ⟨h0, h1, hgt, habs, hz⟩
        exact ⟨⟨h0, h1, habs, hz⟩, by rwa [not_le]⟩
    -- apply the premises to the canonical bands
    have h1 := hC1 x5 x6 h5 h6 h6lt Zlow hZlowcanon
    have h2 := hC2 x5 x6 h5 h6 h6lt Zhigh hZhighcanon
    rw [← Nat.cast_pow] at h1 h2
    rw [← hAdef] at h1 h2
    -- the truncated zero carrier: full, low and high bands
    set Wfull : ℂ := ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
      (((x6:ℝ):ℂ) ^ (s + 1) - ((A:ℝ):ℂ) ^ (s + 1)) / (s * (s + 1)) with hWfull
    set Zlowsum : ℂ := ∑ s ∈ Zlow, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
      (((x6:ℝ):ℂ) ^ (s + 1) - ((A:ℝ):ℂ) ^ (s + 1)) / (s * (s + 1)) with hZlowsum
    set Zhighsum : ℂ := ∑ s ∈ Zhigh, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
      (((x6:ℝ):ℂ) ^ (s + 1) - ((A:ℝ):ℂ) ^ (s + 1)) / (s * (s + 1)) with hZhighsum
    have hWsplit : Wfull = Zlowsum + Zhighsum := by
      rw [hWfull, hZlowsum, hZhighsum, hZlow, hZhigh,
        ← Finset.sum_filter_add_sum_filter_not ZN (fun s => |s.im| ≤ (x6:ℝ))
          (fun s => ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            (((x6:ℝ):ℂ) ^ (s + 1) - ((A:ℝ):ℂ) ^ (s + 1)) / (s * (s + 1)))]
    -- Riesz difference vs main term and carrier, through the module errors
    have hWdef :
        ((∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1)))
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))) = Wfull := by
      rw [hWfull, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hconv :
        ((∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1)))
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))) = Zlowsum + Zhighsum := by
      rw [hWdef]
      exact hWsplit
    -- the frozen difference, in real raw forms
    have hDDbook : ((x6:ℝ) - 1) * (x6:ℝ) / 2 - ((A:ℝ) - 1) * (A:ℝ) / 2
        - ((x6:ℝ)^2 - (A:ℝ)^2) / 2 = -(((x6 - A : ℕ):ℝ) / 2) := by
      rw [Nat.cast_sub hAN]
      ring
    have hreal :
        ((∑ a ∈ Finset.Icc 1 x6, ∑ b ∈ Finset.Icc 1 (x6 - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1))
          - (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 (A - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)))
        = (((∑ a ∈ Finset.Icc 1 x6, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (x6 - a), ArithmeticFunction.vonMangoldt i)
                - ((x6 - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (A - a), ArithmeticFunction.vonMangoldt i)
                - ((A - a : ℕ):ℝ)))
          - (((x6 - A : ℕ):ℝ) / 2))
          - (((∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n)
            - ∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n)
          - ((x6:ℝ)^2 - (A:ℝ)^2) / 2)) := by
      have h6c := hDD x6 hN1
      have hAc' := hDD A hA1
      rw [hIdN, hIdA, h6c, hAc', Nat.cast_sub hAN]
      ring
    -- complex assembly
    have hcplx : (((∑ a ∈ Finset.Icc 1 x6, ∑ b ∈ Finset.Icc 1 (x6 - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1))
          - (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 (A - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) : ℝ) : ℂ)
        = ((((∑ a ∈ Finset.Icc 1 x6, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (x6 - a), ArithmeticFunction.vonMangoldt i)
                - ((x6 - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (A - a), ArithmeticFunction.vonMangoldt i)
                - ((A - a : ℕ):ℝ)))
          - (((x6 - A : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + Zlowsum)
        + Zhighsum
        - (((∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((x6:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))))
        + (((∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((A:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1)))) := by
      rw [hreal]
      push_cast
      linear_combination hconv
    -- numeric bound for the two module errors
    have hNpos : 0 < (x6:ℝ) := by positivity
    have hlogpow : Real.log ((x6:ℝ)^2) = 2 * Real.log (x6:ℝ) := by
      rw [Real.log_pow (x6:ℝ) 2]
      norm_num
    have hlogN : Real.log (x6:ℝ) ≤ (x6:ℝ) := Real.log_le_self (by positivity)
    have hlog2N : Real.log 2 ≤ Real.log (x6:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
    have hAcle : (A:ℝ) ≤ (x6:ℝ) := by exact_mod_cast hAN
    have hA2le : (A:ℝ)^2 ≤ (x6:ℝ)^2 := by
      have hApos : (0:ℝ) ≤ (A:ℝ) := by positivity
      have hx6A : (0:ℝ) ≤ (x6:ℝ) + (A:ℝ) := by linarith
      nlinarith [hAcle, hx6A]
    have hx6sq : (0:ℝ) < (x6:ℝ)^2 := by positivity
    have hBA' : 2 * (A:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2
        ≤ 2 * (Real.log ((x6:ℝ)^2) + 5) := by
      rw [div_le_iff₀ hx6sq]
      have hlognn : (0:ℝ) ≤ Real.log ((x6:ℝ)^2) := Real.log_nonneg (by linarith [hNc3])
      nlinarith [hA2le, hlognn]
    have hA4 : (4:ℝ) * (A:ℝ) ≤ 4 * (x6:ℝ) := by nlinarith [hAcle]
    have hBsum :
        (2 * (x6:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2 + 4 * (x6:ℝ)
          + (2 * (A:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2 + 4 * (A:ℝ)))
        ≤ 26 * (x6:ℝ) := by
      have hsimp : 2 * (x6:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2
          = 2 * (Real.log ((x6:ℝ)^2) + 5) := by
        field_simp
      rw [hsimp, hlogpow]
      rw [hlogpow] at hBA'
      linarith
    -- assemble the norm bound
    have htri : ‖(((∑ a ∈ Finset.Icc 1 x6, ∑ b ∈ Finset.Icc 1 (x6 - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1))
          - (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 (A - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) : ℝ) : ℂ)‖
        ≤ ‖((((∑ a ∈ Finset.Icc 1 x6, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (x6 - a), ArithmeticFunction.vonMangoldt i)
                - ((x6 - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (A - a), ArithmeticFunction.vonMangoldt i)
                - ((A - a : ℕ):ℝ)))
          - (((x6 - A : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + Zlowsum)‖
          + ‖Zhighsum‖
          + ‖(((∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
            - ((((x6:ℝ)^2 / 2 : ℝ) : ℂ)
            - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
              ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))))‖
          + ‖(((∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
            - ((((A:ℝ)^2 / 2 : ℝ) : ℂ)
            - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
              ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))))‖ := by
      rw [hcplx]
      set δN : ℂ := (((∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((x6:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1)))) with hδN
      set δA : ℂ := (((∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((A:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1)))) with hδA
      set X : ℂ := ((((∑ a ∈ Finset.Icc 1 x6, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (x6 - a), ArithmeticFunction.vonMangoldt i)
                - ((x6 - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (A - a), ArithmeticFunction.vonMangoldt i)
                - ((A - a : ℕ):ℝ)))
          - (((x6 - A : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + Zlowsum) with hX
      have t1 : ‖X + Zhighsum - δN + δA‖
          ≤ ‖X + Zhighsum - δN‖ + ‖δA‖ := by
        show ‖X + Zhighsum + (-δN) + δA‖ ≤ ‖X + Zhighsum + (-δN)‖ + ‖δA‖
        exact norm_add_le _ _
      have t2 : ‖X + Zhighsum - δN‖
          ≤ ‖X + Zhighsum‖ + ‖-δN‖ := by
        show ‖X + Zhighsum + (-δN)‖ ≤ ‖X + Zhighsum‖ + ‖-δN‖
        exact norm_add_le _ _
      have t3 : ‖-δN‖ = ‖δN‖ := norm_neg _
      have t4 : ‖X + Zhighsum‖ ≤ ‖X‖ + ‖Zhighsum‖ := norm_add_le _ _
      linarith
    have hC3' : (26:ℝ) ≤ 26 / (Real.log 2)^2 * (Real.log (x6:ℝ))^2 := by
      have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hLsq : (Real.log 2)^2 ≤ (Real.log (x6:ℝ))^2 := by
        have hLS : (0:ℝ) ≤ Real.log (x6:ℝ) + Real.log 2 := by linarith
        nlinarith [hlog2N, hLS]
      have hmul : 26 / (Real.log 2)^2 * (Real.log 2)^2
          ≤ 26 / (Real.log 2)^2 * (Real.log (x6:ℝ))^2 := by
        have hXpos : (0:ℝ) ≤ 26 / (Real.log 2)^2 := by positivity
        nlinarith [hLsq, hXpos]
      have hcancel : 26 / (Real.log 2)^2 * (Real.log 2)^2 = 26 := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    have hC3N : (26:ℝ) * (x6:ℝ) ≤ 26 / (Real.log 2)^2 * (x6:ℝ) * (Real.log (x6:ℝ))^2 := by
      have hnonneg : 0 ≤ (x6:ℝ) := by positivity
      nlinarith [hC3', hnonneg]
    have hfin : ‖(((∑ a ∈ Finset.Icc 1 x6, ∑ b ∈ Finset.Icc 1 (x6 - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1))
          - (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 (A - a),
            (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) : ℝ) : ℂ)‖
        ≤ (C1 + C2 + 26 / (Real.log 2)^2) * (x6:ℝ) * (Real.log (x6:ℝ))^2 := by
      have h12 : ‖((((∑ a ∈ Finset.Icc 1 x6, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (x6 - a), ArithmeticFunction.vonMangoldt i)
                - ((x6 - a : ℕ):ℝ))
            - ∑ a ∈ Finset.Icc 1 A, ArithmeticFunction.vonMangoldt a *
              ((∑ i ∈ Finset.Icc 1 (A - a), ArithmeticFunction.vonMangoldt i)
                - ((A - a : ℕ):ℝ)))
          - (((x6 - A : ℕ):ℝ) / 2) : ℝ) : ℂ)
        + Zlowsum)‖ ≤ C1 * (x6:ℝ) * (Real.log (x6:ℝ))^2 := h1
      have h22 : ‖Zhighsum‖ ≤ C2 * (x6:ℝ) * (Real.log (x6:ℝ))^2 := h2
      have hBN : ‖(((∑ n ∈ Finset.Icc 1 x6, ((x6 - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((x6:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((x6:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))))‖
          ≤ 2 * (x6:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2 + 4 * (x6:ℝ) := hZNb
      have hBA : ‖(((∑ n ∈ Finset.Icc 1 A, ((A - n : ℕ):ℝ) * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)
          - ((((A:ℝ)^2 / 2 : ℝ) : ℂ)
          - ∑ s ∈ ZN, ((analyticOrderNatAt riemannZeta s : ℕ) : ℂ) *
            ((A:ℝ):ℂ) ^ (s + 1) / (s * (s + 1))))‖
          ≤ 2 * (A:ℝ)^2 * (Real.log ((x6:ℝ)^2) + 5) / (x6:ℝ)^2 + 4 * (A:ℝ) := hZAb
      linarith [htri, h12, h22, hBN, hBA, hBsum, hC3N]
    -- convert back to the frozen statement
    rw [Complex.norm_real] at hfin
    exact hfin
