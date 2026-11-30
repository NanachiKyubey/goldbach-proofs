import Mathlib

open scoped BigOperators

-- child 1 zh: 精确有理点上的短前缀界。在模数平方以下统一控制每个前缀，以模数平方作为归一化尺度。
-- child 1 en: Bound all exact-rational initial sums below the modulus squared using the modulus squared as scale.
-- child 2 zh: 精确有理点上的匹配尺度界。当前缀长度介于模数平方和四倍模数平方之间时，按实际长度控制。
-- child 2 en: At the exact rational center, bound initial sums of length between the modulus squared and four times that scale.

theorem Conjectures.Cuts.Cut0b3120c1987a73bf9dd558c0
    (hShort : let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I);
      ∀ θ : ℝ, 0 < θ → ∃ T : ℕ, ∀ p : ℕ, Nat.Prime p →
        let q := p^2; T ≤ q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q →
        ∀ M : ℕ, M ≤ q^2 → ‖S M ((a : ℝ) / (q : ℝ))‖ ≤ ((q^2 : ℕ) : ℝ)^((3 : ℝ)/4 + θ))
    (hMatched : let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N,
      ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I);
      ∀ θ : ℝ, 0 < θ → ∃ T : ℕ, ∀ M p : ℕ, T ≤ M → 2 ≤ M → Nat.Prime p →
        let q := p^2; q^2 ≤ M → M ≤ 4*q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q →
        ‖S M ((a : ℝ) / (q : ℝ))‖ ≤ (M : ℝ)^((3 : ℝ)/4 + θ)) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → Nat.Prime p → let q := p^2; q^2 ≤ N → N ≤ 4*q^2 → ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ e : ℝ, |e| ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → ‖S N ((a : ℝ)/(q : ℝ)+e)‖ ≤ (N : ℝ)^((3 : ℝ)/4+η)) := by
  have finite_weighted_prefix_bound (n : ℕ) (a w : ℕ → ℂ) (M D : ℝ)
      (hM : 0 ≤ M)
      (hPrefix : ∀ m ≤ n + 1, ‖∑ k ∈ Finset.range m, a k‖ ≤ M)
      (hUnit : ∀ i, ‖w i‖ ≤ 1)
      (hStep : ∀ i, ‖w (i + 1) - w i‖ ≤ D) :
      ‖∑ k ∈ Finset.range (n + 1), a k * w k‖ ≤ M * (1 + (n : ℝ) * D) := by
    have hParts := Finset.sum_range_by_parts' a w (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hParts
    rw [hParts]
    have hLast : ‖(∑ k ∈ Finset.range (n + 1), a k) * w n‖ ≤ M := by
      rw [norm_mul]
      simpa only [mul_one] using
        mul_le_mul (hPrefix _ le_rfl) (hUnit n) (norm_nonneg _) hM
    have hTail :
        ‖∑ i ∈ Finset.range n, (∑ j ∈ Finset.range (i + 1), a j) * (w (i + 1) - w i)‖ ≤
          (n : ℝ) * (M * D) := calc
      _ ≤ ∑ i ∈ Finset.range n, ‖(∑ j ∈ Finset.range (i + 1), a j) * (w (i + 1) - w i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, M * D := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul (hPrefix _ (by have := Finset.mem_range.mp hi; omega)) (hStep i)
          (norm_nonneg _) hM
      _ = _ := by simp
    calc
      _ ≤ M + (n : ℝ) * (M * D) := (norm_sub_le _ _).trans (add_le_add hLast hTail)
      _ = _ := by ring

  have bounded_phase_perturbation (n : ℕ) (a : ℕ → ℂ) (β M : ℝ) (hM : 0 ≤ M)
      (hPrefix : ∀ m ≤ n + 1, ‖∑ k ∈ Finset.range m, a k‖ ≤ M) :
      ‖∑ k ∈ Finset.range (n + 1), a k * Complex.exp (Complex.I * ((β : ℂ) * (k : ℂ)))‖ ≤
        M * (1 + (n : ℝ) * ‖β‖) := by
    let w := fun k : ℕ => Complex.exp (Complex.I * ((β : ℂ) * (k : ℂ)))
    have hUnit (k : ℕ) : ‖w k‖ ≤ 1 := by
      simp [w, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hStep (k : ℕ) : ‖w (k + 1) - w k‖ ≤ ‖β‖ := by
      have hMul : w (k + 1) = w k * Complex.exp (Complex.I * (β : ℂ)) := by
        dsimp [w]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hMul, ← mul_sub_one, norm_mul]
      simpa only [one_mul] using
        mul_le_mul (hUnit k) (Real.norm_exp_I_mul_ofReal_sub_one_le (x := β))
          (norm_nonneg _) (zero_le_one' ℝ)
    exact finite_weighted_prefix_bound n a w M ‖β‖ hM hPrefix hUnit hStep
  intro S η hη
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  obtain ⟨Tshort, hs⟩ := hShort δ hδ
  obtain ⟨Tmatched, hm⟩ := hMatched δ hδ
  have hLimit : Filter.Tendsto (fun N : ℕ => (N : ℝ)^δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨Tphase, ht⟩ := Filter.eventually_atTop.mp
    (hLimit.eventually_ge_atTop (1 + 4 * Real.pi))
  let T := max (max Tshort Tmatched) Tphase
  refine ⟨4*T, ?_⟩
  intro N p hN hNtwo hp q hqN hNq a ha e he
  have hTq : T ≤ q^2 := by omega
  have hTs : Tshort ≤ q^2 := (le_max_left _ _).trans ((le_max_left _ _).trans hTq)
  have hTm : Tmatched ≤ q^2 := (le_max_right _ _).trans ((le_max_left _ _).trans hTq)
  have hTt : Tphase ≤ N := (le_max_right _ _).trans (hTq.trans hqN)
  have hqp : 0 < q := by dsimp [q]; exact pow_pos hp.pos _
  have hqTwo : 2 ≤ q^2 := calc
    2 ≤ (2 : ℕ)^4 := by decide
    _ ≤ p^4 := Nat.pow_le_pow_left hp.two_le _
    _ = q^2 := by dsimp [q]; rw [← pow_mul]
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hqp
  let A := fun m : ℕ => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (m : ℝ) * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I)
  let B := (N : ℝ)^((3 : ℝ)/4 + δ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hPrefix : ∀ M ≤ N, ‖∑ m ∈ Finset.range M, A m‖ ≤ B := by
    intro M hMN
    change ‖S M ((a : ℝ)/(q : ℝ))‖ ≤ B
    by_cases hM : M ≤ q^2
    · refine (hs p hp hTs a ha M hM).trans ?_
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqN) (by positivity)
    · have hqM : q^2 ≤ M := Nat.le_of_lt (Nat.lt_of_not_ge hM)
      refine (hm M p (hTm.trans hqM) (hqTwo.trans hqM) hp hqM (hMN.trans hNq) a ha).trans ?_
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hMN) (by positivity)
  have hArc : (N : ℝ) * |e| ≤ 2 := by
    have hNqR : (N : ℝ) ≤ 4 * (q : ℝ)^2 := by exact_mod_cast hNq
    have hRoot : Real.sqrt (N : ℝ) ≤ 2 * (q : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hNqR]⟩
    have hIn := (le_div_iff₀ (by positivity : 0 < (q : ℝ) * Real.sqrt (N : ℝ))).mp he
    calc
      (N : ℝ) * |e| = Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * |e|) := by
        rw [← mul_assoc, Real.mul_self_sqrt hNp.le]
      _ ≤ (2 * (q : ℝ)) * (Real.sqrt (N : ℝ) * |e|) :=
        mul_le_mul_of_nonneg_right hRoot (by positivity)
      _ = 2 * (|e| * ((q : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ ≤ 2 := by linarith only [hIn]
  let β := 2 * Real.pi * e
  let n := N - 1
  have hn : n + 1 = N := by dsimp [n]; omega
  have hβ : ‖β‖ = (2 * Real.pi) * |e| := by
    dsimp [β]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hVariation : (n : ℝ) * ‖β‖ ≤ 4 * Real.pi := by
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ N by omega)
    calc
      _ ≤ (N : ℝ) * ‖β‖ := mul_le_mul_of_nonneg_right hnN (norm_nonneg _)
      _ = (2 * Real.pi) * ((N : ℝ) * |e|) := by rw [hβ]; ring
      _ ≤ 4 * Real.pi := (mul_le_mul_of_nonneg_left hArc (by positivity)).trans_eq (by ring)
  have hShift : S N ((a : ℝ)/(q : ℝ) + e) =
      ∑ m ∈ Finset.range N, A m * Complex.exp (Complex.I * ((β : ℂ) * (m : ℂ))) := by
    dsimp only [S]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [A]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    apply congrArg (fun z : ℂ => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp z)
    dsimp [β]
    push_cast
    ring
  have hTransfer := bounded_phase_perturbation n A β B hB (by simpa only [hn] using hPrefix)
  have hSize : ‖S N ((a : ℝ)/(q : ℝ) + e)‖ ≤ B * (1 + (n : ℝ) * ‖β‖) := by
    rw [hShift]
    simpa only [hn] using hTransfer
  calc
    _ ≤ B * (1 + (n : ℝ) * ‖β‖) := hSize
    _ ≤ B * (N : ℝ)^δ :=
      mul_le_mul_of_nonneg_left ((add_le_add_right hVariation 1).trans (ht N hTt)) hB
    _ = (N : ℝ)^((3 : ℝ)/4+η) := by
      dsimp [B]
      rw [← Real.rpow_add hNp]
      congr 1
      dsimp [δ]
      ring
