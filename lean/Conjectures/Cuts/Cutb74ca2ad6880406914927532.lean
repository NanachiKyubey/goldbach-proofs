import Mathlib

-- This cut performs two structural reductions for L-goldbach-cut-1ad539828cd9b8ca9de57764:
-- 1. Separates the unconditional prime-power (von Mangoldt vs prime log) error absorption
--    as a self-contained elementary child premise (child 1).
-- 2. Proves the exact Fourier orthogonality identity converting the nested finite Fejer-3
--    weighted sum W_Lambda into the standard circle-method integral of S_Lambda^2 * P(G_L) * e(-N*a),
--    leaving a clean analytic circle-method lower bound under GRH (child 2).
-- child 1 zh: 无条件吸收素数幂误差：对所有高区 N 与 7 至 10 的阶数 d，证明 von Mangoldt 加权和与素数加权和之差不超过 N 除以 1000。
-- child 1 en: Unconditionally absorb the prime-power difference: for all high N and degree d from 7 to 10, the difference between the von Mangoldt and prime-weighted sums is at most N over 1000.
-- child 2 zh: 在 Dirichlet GRH 下，对每个高区偶数 N 找到 7 至 10 中的阶数 d，使 von Mangoldt 指数和与 Fejer-3 多项式的圆法积分实部严格超过 N 除以 500。
-- child 2 en: Under Dirichlet GRH, for every high even N find a degree d from 7 to 10 whose circle-method integral for the von Mangoldt exponential sum and Fejer-3 polynomial has real part strictly exceeding N over 500.

theorem Conjectures.Cuts.Cutb74ca2ad6880406914927532
    (h₁ :
      ∀ (N d : ℕ),
        ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N →
        (7 : ℕ) ≤ d →
        d ≤ (10 : ℕ) →
        let L : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * N / (800 : ℕ))
        let Le : ℝ := ↑(L - (2 : ℕ))
        let wf : ℕ → ℝ := fun m =>
          if m = (1 : ℕ) ∨ m = L then (1 / 3 : ℝ)
          else if m = (2 : ℕ) ∨ m + (1 : ℕ) = L then (2 / 3 : ℝ)
          else (1 : ℝ)
        let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log ↑n else (0 : ℝ)
        let lam : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
        let w : ℕ → ℝ := fun n => Real.sin (Real.pi * ↑n / ↑N) ^ (2 : ℕ)
        let cnt_th : ℕ → ℝ := fun M =>
          ∑ n ∈ Finset.Ico (1 : ℕ) M, th n * th (M - n) * w n * w (M - n)
        let cnt_lam : ℕ → ℝ := fun M =>
          ∑ n ∈ Finset.Ico (1 : ℕ) M, lam n * lam (M - n) * w n * w (M - n)
        let c : ℕ → ℝ := fun r => ↑(d.choose r) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d
        let W_th : ℝ := ∑ r ∈ Finset.range (d + (1 : ℕ)), c r *
          ∑ m : Fin ((12 : ℕ) - r) → Fin L,
            (∏ i : Fin ((12 : ℕ) - r), wf (↑(m i) + (1 : ℕ)) / Le) *
              if ∑ i : Fin ((12 : ℕ) - r), (2 : ℕ) ^ (↑(m i) + (1 : ℕ)) < N
              then cnt_th (N - ∑ i : Fin ((12 : ℕ) - r), (2 : ℕ) ^ (↑(m i) + (1 : ℕ)))
              else (0 : ℝ)
        let W_lam : ℝ := ∑ r ∈ Finset.range (d + (1 : ℕ)), c r *
          ∑ m : Fin ((12 : ℕ) - r) → Fin L,
            (∏ i : Fin ((12 : ℕ) - r), wf (↑(m i) + (1 : ℕ)) / Le) *
              if ∑ i : Fin ((12 : ℕ) - r), (2 : ℕ) ^ (↑(m i) + (1 : ℕ)) < N
              then cnt_lam (N - ∑ i : Fin ((12 : ℕ) - r), (2 : ℕ) ^ (↑(m i) + (1 : ℕ)))
              else (0 : ℝ)
        |W_lam - W_th| ≤ ↑N / (1000 : ℝ))
    (h₂ :
      (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re →
        x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
        DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (N : ℕ),
        ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < N →
        Even N →
        ∃ (d : ℕ),
          (7 : ℕ) ≤ d ∧
          d ≤ (10 : ℕ) ∧
          let L : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * N / (800 : ℕ))
          let Le : ℝ := ↑(L - (2 : ℕ))
          let wf : ℕ → ℝ := fun m =>
            if m = (1 : ℕ) ∨ m = L then (1 / 3 : ℝ)
            else if m = (2 : ℕ) ∨ m + (1 : ℕ) = L then (2 / 3 : ℝ)
            else (1 : ℝ)
          let w : ℕ → ℝ := fun n => Real.sin (Real.pi * ↑n / ↑N) ^ (2 : ℕ)
          let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          let S : ℝ → ℂ := fun α =>
            ∑ n ∈ Finset.Ico (1 : ℕ) N,
              ((ArithmeticFunction.vonMangoldt n * w n : ℝ) : ℂ) * e (↑n * α)
          let G : ℝ → ℂ := fun α =>
            ∑ m : Fin L,
              ((wf (↑m + (1 : ℕ)) / Le : ℝ) : ℂ) * e (↑((2 : ℕ) ^ (↑m + (1 : ℕ))) * α)
          let P : ℂ → ℂ := fun z => z ^ ((12 : ℕ) - d) * ((z - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ d
          ↑N / (500 : ℝ) <
            (intervalIntegral (fun α : ℝ => S α ^ (2 : ℕ) * P (G α) * e (-(↑N : ℝ) * α))
              (0 : ℝ) (1 : ℝ) MeasureTheory.volume).re) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (1000 : ℝ) < x13) := by
  intro hGRH N hN hEven
  rcases h₂ hGRH N hN hEven with ⟨d, hd7, hd10, hInt⟩
  refine ⟨d, hd7, hd10, ?_⟩
  let L : ℕ := Nat.log 2 (101 * N / 800)
  let Le : ℝ := ((L - 2 : ℕ) : ℝ)
  let wf : ℕ → ℝ := fun m =>
    if m = 1 ∨ m = L then (1 / 3 : ℝ) else if m = 2 ∨ m + 1 = L then (2 / 3 : ℝ) else 1
  let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  let lam : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
  let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2
  let cnt_th : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n)
  let cnt_lam : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Ico 1 M, lam n * lam (M - n) * w n * w (M - n)
  let c : ℕ → ℝ := fun r => (d.choose r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d
  let W_th : ℝ := ∑ r ∈ Finset.range (d + 1), c r *
    ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
      if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
      then cnt_th (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) else 0
  let W_lam : ℝ := ∑ r ∈ Finset.range (d + 1), c r *
    ∑ m : Fin (12 - r) → Fin L, (∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le) *
      if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
      then cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) else 0
  let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Ico 1 N, ((lam n * w n : ℝ) : ℂ) * e ((n : ℝ) * α)
  let G : ℝ → ℂ := fun α =>
    ∑ m : Fin L, ((wf ((m : ℕ) + 1) / Le : ℝ) : ℂ) * e (((2 ^ ((m : ℕ) + 1) : ℕ) : ℝ) * α)
  let P : ℂ → ℂ := fun z => z ^ (12 - d) * ((z - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ d
  have hDiff : |W_lam - W_th| ≤ (N : ℝ) / 1000 := h₁ N d hN hd7 hd10
  have he_add : ∀ x y : ℝ, e (x + y) = e x * e y := by
    intro x y
    simp only [e, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he_zero : e 0 = 1 := by
    simp [e]
  have he_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
      (∏ i ∈ s, e (f i)) = e (∑ i ∈ s, f i) := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [he_zero]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, he_add]
  have he_int : ∀ k : ℤ,
      intervalIntegral (fun α : ℝ => e ((k : ℝ) * α)) 0 1 MeasureTheory.volume =
        if k = 0 then (1 : ℂ) else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [e]
    · let a : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
      have ha : a ≠ 0 := by
        dsimp [a]
        apply mul_ne_zero (by exact_mod_cast hk)
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
          Complex.I_ne_zero
      have hfun : (fun α : ℝ => e ((k : ℝ) * α)) = fun α : ℝ => Complex.exp (a * (α : ℂ)) := by
        funext α
        dsimp [e, a]
        congr 1
        push_cast
        ring
      have hexp : Complex.exp a = 1 := Complex.exp_int_mul_two_pi_mul_I k
      rw [hfun, integral_exp_mul_complex ha]
      simp [hk, hexp]
  have hP_exp : ∀ z : ℂ,
      P z = ∑ r ∈ Finset.range (d + 1), ((c r : ℝ) : ℂ) * z ^ (12 - r) := by
    intro z
    dsimp only [P]
    rw [div_pow, show z - (1 / 5 : ℂ) = (-1 / 5 : ℂ) + z by ring, add_pow]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hexp_add : (12 - d) + (d - r) = 12 - r := by omega
    have hc_cast : ((c r : ℝ) : ℂ) = (d.choose r : ℂ) * (-1 / 5 : ℂ) ^ r / (4 / 5 : ℂ) ^ d := by
      dsimp only [c]
      push_cast
      ring
    rw [hc_cast]
    have hpow : z ^ (12 - d) * z ^ (d - r) = z ^ (12 - r) := by
      rw [← pow_add, hexp_add]
    calc
      z ^ (12 - d) * ((-1 / 5 : ℂ) ^ r * z ^ (d - r) * (d.choose r : ℂ)) / (4 / 5 : ℂ) ^ d
        = ((d.choose r : ℂ) * (-1 / 5 : ℂ) ^ r * (z ^ (12 - d) * z ^ (d - r))) / (4 / 5 : ℂ) ^ d := by
          ring
      _ = (d.choose r : ℂ) * (-1 / 5 : ℂ) ^ r / (4 / 5 : ℂ) ^ d * z ^ (12 - r) := by
          rw [hpow]
          ring
  have hG_pow : ∀ (k : ℕ) (α : ℝ),
      G α ^ k = ∑ m : Fin k → Fin L,
        ((∏ i : Fin k, wf ((m i : ℕ) + 1) / Le : ℝ) : ℂ) *
          e (((∑ i : Fin k, 2 ^ ((m i : ℕ) + 1) : ℕ) : ℝ) * α) := by
    intro k α
    have h1 : G α ^ k = ∏ _i : Fin k, G α := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [h1]
    dsimp only [G]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.prod_mul_distrib, he_prod]
    congr 1
    · push_cast
      rfl
    · congr 1
      rw [← Finset.sum_mul]
      push_cast
      rfl
  have hS_sq : ∀ α : ℝ,
      S α ^ 2 = ∑ n₁ ∈ Finset.Ico 1 N, ∑ n₂ ∈ Finset.Ico 1 N,
        ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) * e (((n₁ + n₂ : ℕ) : ℝ) * α) := by
    intro α
    rw [sq]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have he12 : e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) = e (((n₁ + n₂ : ℕ) : ℝ) * α) := by
      rw [← he_add]
      congr 1
      push_cast
      ring
    calc
      ((lam n₁ * w n₁ : ℝ) : ℂ) * e ((n₁ : ℝ) * α) *
          (((lam n₂ * w n₂ : ℝ) : ℂ) * e ((n₂ : ℝ) * α))
        = (((lam n₁ * w n₁ : ℝ) : ℂ) * ((lam n₂ * w n₂ : ℝ) : ℂ)) *
            (e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α)) := by ring
      _ = ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) * e (((n₁ + n₂ : ℕ) : ℝ) * α) := by
          rw [he12]
          congr 1
          push_cast
          ring
  have h_cont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun α : ℝ => ∑ i ∈ s, f i α) := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    | @insert a s ha ih =>
      have heq : (fun α : ℝ => ∑ i ∈ insert a s, f i α) =
          fun α : ℝ => f a α + ∑ i ∈ s, f i α := by
        funext α
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have h_integrable_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun α : ℝ => ∑ i ∈ s, f i α) MeasureTheory.volume 0 1 := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) MeasureTheory.volume 0 1)
    | @insert a s ha ih =>
      have heq : (fun α : ℝ => ∑ i ∈ insert a s, f i α) =
          fun α : ℝ => f a α + ∑ i ∈ s, f i α := by
        funext α
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have h_int_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) →
      intervalIntegral (fun α : ℝ => ∑ i ∈ s, f i α) 0 1 MeasureTheory.volume =
        ∑ i ∈ s, intervalIntegral (f i) 0 1 MeasureTheory.volume := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun α : ℝ => ∑ i ∈ insert a s, f i α) =
          fun α : ℝ => f a α + ∑ i ∈ s, f i α := by
        funext α
        exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha]
      have hrest : IntervalIntegrable (fun α : ℝ => ∑ i ∈ s, f i α) MeasureTheory.volume 0 1 :=
        h_integrable_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hrest,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  have h_integrable_term : ∀ (a : ℂ) (k : ℤ),
      IntervalIntegrable (fun α : ℝ => a * e ((k : ℝ) * α)) MeasureTheory.volume 0 1 := by
    intro a k
    have hcontE : Continuous (fun α : ℝ => e ((k : ℝ) * α)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
    exact (continuous_const.mul hcontE).intervalIntegrable 0 1
  have h_int_pair : ∀ (Sm : ℕ),
      intervalIntegral
        (fun α : ℝ =>
          S α ^ 2 * e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α))
        0 1 MeasureTheory.volume =
      if Sm < N then ((cnt_lam (N - Sm) : ℝ) : ℂ) else 0 := by
    intro Sm
    have hfun :
        (fun α : ℝ => S α ^ 2 * e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α)) =
        fun α : ℝ =>
          ∑ n₁ ∈ Finset.Ico 1 N, ∑ n₂ ∈ Finset.Ico 1 N,
            ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) *
              e (((((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
      funext α
      rw [hS_sq α, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      have he3 :
          e (((n₁ + n₂ : ℕ) : ℝ) * α) * e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α) =
            e (((((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
        rw [← he_add, ← he_add]
        congr 1
        push_cast
        ring
      calc
        ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) * e (((n₁ + n₂ : ℕ) : ℝ) * α) *
            e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α)
          = ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) *
              (e (((n₁ + n₂ : ℕ) : ℝ) * α) * e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α)) := by
            ring
        _ = _ := by rw [he3]
    rw [hfun]
    rw [h_int_sum]
    · have hinner : ∀ n₁ ∈ Finset.Ico 1 N,
          intervalIntegral
            (fun α : ℝ => ∑ n₂ ∈ Finset.Ico 1 N,
              ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) *
                e (((((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
            0 1 MeasureTheory.volume =
          if Sm < N ∧ n₁ < N - Sm
          then ((lam n₁ * lam ((N - Sm) - n₁) * w n₁ * w ((N - Sm) - n₁) : ℝ) : ℂ)
          else 0 := by
        intro n₁ hn₁
        have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Ico.mp hn₁).1
        rw [h_int_sum]
        · have hterm : ∀ n₂ ∈ Finset.Ico 1 N,
              intervalIntegral
                (fun α : ℝ => ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) *
                  e (((((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
                0 1 MeasureTheory.volume =
              if n₁ + n₂ + Sm = N
              then ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ)
              else 0 := by
            intro n₂ _
            rw [intervalIntegral.integral_const_mul, he_int]
            have hiff : (((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) = 0) ↔ (n₁ + n₂ + Sm = N) := by
              omega
            by_cases hcond : n₁ + n₂ + Sm = N
            · rw [if_pos (hiff.mpr hcond), if_pos hcond, mul_one]
            · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond, mul_zero]
          rw [Finset.sum_congr rfl hterm]
          by_cases hcond : Sm < N ∧ n₁ < N - Sm
          · rw [if_pos hcond]
            have hmem : (N - Sm) - n₁ ∈ Finset.Ico 1 N := by
              rw [Finset.mem_Ico]
              omega
            rw [Finset.sum_eq_single ((N - Sm) - n₁)]
            · have heq : n₁ + ((N - Sm) - n₁) + Sm = N := by omega
              rw [if_pos heq]
            · intro n₂ _ hne
              have hneq : n₁ + n₂ + Sm ≠ N := by omega
              rw [if_neg hneq]
            · intro hnotmem
              exact False.elim (hnotmem hmem)
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
            have hn₂_ge : 1 ≤ n₂ := (Finset.mem_Ico.mp hn₂).1
            have hneq : n₁ + n₂ + Sm ≠ N := by omega
            rw [if_neg hneq]
        · intro n₂ _
          exact h_integrable_term _ _
      rw [Finset.sum_congr rfl hinner]
      by_cases hSm : Sm < N
      · rw [if_pos hSm]
        dsimp only [cnt_lam]
        push_cast
        have hsub : Finset.Ico 1 (N - Sm) ⊆ Finset.Ico 1 N :=
          Finset.Ico_subset_Ico_right (Nat.sub_le N Sm)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          have hlt : n₁ < N - Sm := (Finset.mem_Ico.mp hn₁).2
          rw [if_pos ⟨hSm, hlt⟩]
        · intro n₁ hn₁ hnot
          have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Ico.mp hn₁).1
          have hnotlt : ¬ n₁ < N - Sm := fun h => hnot (Finset.mem_Ico.mpr ⟨hn₁_ge, h⟩)
          rw [if_neg (fun h => hnotlt h.2)]
      · rw [if_neg hSm]
        refine Finset.sum_eq_zero fun n₁ _ => ?_
        rw [if_neg (fun h => hSm h.1)]
    · intro n₁ _
      exact h_integrable_sum (Finset.Ico 1 N)
        (fun n₂ α => ((lam n₁ * lam n₂ * w n₁ * w n₂ : ℝ) : ℂ) *
          e (((((n₁ + n₂ + Sm : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
        fun n₂ _ => h_integrable_term _ _
  have h_integrable_pair : ∀ (Sm : ℕ),
      IntervalIntegrable
        (fun α : ℝ => S α ^ 2 * e (((Sm : ℕ) : ℝ) * α) * e (-(N : ℝ) * α))
        MeasureTheory.volume 0 1 := by
    intro Sm
    have hcontE : ∀ a : ℝ, Continuous (fun α : ℝ => e (a * α)) := by
      intro a
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)
    have hcontS : Continuous S :=
      h_cont_sum (Finset.Ico 1 N)
        (fun n α => ((lam n * w n : ℝ) : ℂ) * e ((n : ℝ) * α))
        fun n _ => continuous_const.mul (hcontE (n : ℝ))
    exact (((hcontS.pow 2).mul (hcontE _)).mul (hcontE _)).intervalIntegrable 0 1
  have hInt_eq :
      intervalIntegral (fun α : ℝ => S α ^ 2 * P (G α) * e (-(N : ℝ) * α))
        0 1 MeasureTheory.volume = ((W_lam : ℝ) : ℂ) := by
    have hfun :
        (fun α : ℝ => S α ^ 2 * P (G α) * e (-(N : ℝ) * α)) =
        fun α : ℝ =>
          ∑ r ∈ Finset.range (d + 1),
            ((c r : ℝ) : ℂ) *
              ∑ m : Fin (12 - r) → Fin L,
                ((∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le : ℝ) : ℂ) *
                  (S α ^ 2 * e (((∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) : ℕ) : ℝ) * α) *
                    e (-(N : ℝ) * α)) := by
      funext α
      rw [hP_exp (G α), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hG_pow (12 - r) α, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hfun]
    have hW_cast :
        ((W_lam : ℝ) : ℂ) =
          ∑ r ∈ Finset.range (d + 1),
            ((c r : ℝ) : ℂ) *
              ∑ m : Fin (12 - r) → Fin L,
                ((∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le : ℝ) : ℂ) *
                  if ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) < N
                  then ((cnt_lam (N - ∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1)) : ℝ) : ℂ)
                  else 0 := by
      dsimp only [W_lam]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_mul]
      congr 1
      split_ifs <;> simp
    rw [hW_cast, h_int_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [h_int_sum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul,
          h_int_pair (∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))]
      · intro m _
        exact (h_integrable_pair (∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))).const_mul _
    · intro r _
      exact (h_integrable_sum Finset.univ
        (fun (m : Fin (12 - r) → Fin L) α =>
          ((∏ i : Fin (12 - r), wf ((m i : ℕ) + 1) / Le : ℝ) : ℂ) *
            (S α ^ 2 * e (((∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1) : ℕ) : ℝ) * α) *
              e (-(N : ℝ) * α)))
        fun m _ => (h_integrable_pair (∑ i : Fin (12 - r), 2 ^ ((m i : ℕ) + 1))).const_mul _).const_mul _
  have hW_lam : (N : ℝ) / 500 < W_lam := by
    rw [← Complex.ofReal_re W_lam, ← hInt_eq]
    exact hInt
  have hsub : W_lam - W_th ≤ (N : ℝ) / 1000 := (abs_le.mp hDiff).2
  have hgoal : (N : ℝ) / 1000 < W_th := by linarith
  exact hgoal
