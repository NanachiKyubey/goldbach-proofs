import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

/-
Major and minor arc cut of the one-sided model comparison M(n) ≤ 2 R(n) + ε n, which is child 2
of the W = 30 model cut of L-goldbach-beaumont-three-target-window.

Symbols: th k = log k on primes and 0 otherwise; I(n) is the central window 3p ≤ 2n ≤ 6p;
S(α) = sum over p in I(n) of th p e(pα); T(α) = sum over q ≤ n + 2 of th q e(qα);
K(α) = sum over j = 0, 1, 2 of e(-(n + 2j - 2)α); F = S T K. Orthogonality gives
the integral of F over [0, 1] equal to R(n). The major arcs are the points within Q/(qn) of a/q
with q ≤ Q = (log₂(n + 2))², and the minor arcs are their complement.
-/

-- child 1 zh: 主弧下界（已知类型的输入）：对每个 ε>0，充分大的偶数 n 满足 M(n) ≤ 2·Re∫₀¹ 1_𝔐(α) S(α) T(α) K(α) dα + ε·n。这里 S 是中心窗内素数对数权的指数和，T 是 q ≤ n+2 的素数对数权指数和，K(α) = Σ_{j=0,1,2} e(−(n+2j−2)α)，𝔐 是 q ≤ Q = (log₂(n+2))²、半径 Q/(qn) 的 Farey 主弧，M 是模 30 局部模型。主弧积分的主项是截断到 Q 的奇异级数乘以中心窗长度，Siegel–Walfisz 定理给出 o(n) 误差，而截断奇异级数至少约为模 30 局部因子的 0.94 倍，故允许损失因子 2。
-- child 1 en: Major arc lower bound (a known-type input): for every ε>0 and every large even n, M(n) ≤ 2·Re∫₀¹ 1_𝔐(α) S(α) T(α) K(α) dα + ε·n. Here S is the log-weighted prime exponential sum over the central window, T the one over primes q ≤ n+2, K(α) = Σ_{j=0,1,2} e(−(n+2j−2)α), 𝔐 the Farey major arcs with q ≤ Q = (log₂(n+2))² and radius Q/(qn), and M the mod 30 local model. The major arc main term is the singular series truncated at Q times the window length, with o(n) error from Siegel–Walfisz, and the truncated series is at least about 0.94 times the mod 30 local factor, so a loss factor 2 is allowed.
-- child 2 zh: 次弧单侧控制（解析核心）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ 1_{𝔐ᶜ}(α) S(α) T(α) K(α) dα ≥ −ε·n，即同一三目标积分在主弧补集上的实部至多有 o(n) 的负贡献。这是二元哥德巴赫型问题的次弧障碍。
-- child 2 en: One-sided minor arc control (the analytic core): for every ε>0 and every large even n, Re∫₀¹ 1_{𝔐ᶜ}(α) S(α) T(α) K(α) dα ≥ −ε·n, so the same three-target integral over the complement of the major arcs has at most an o(n) negative real part. This is the minor arc obstacle of binary Goldbach-type problems.

theorem Conjectures.Cuts.Cutbf1b5523d958a1bd3ea4295e
    (h₁ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let th : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let I : Finset ℕ := (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p)
      let F : ℝ → ℂ := fun α =>
        (∑ p ∈ I, ((th p : ℝ) : ℂ) * e ((p : ℝ) * α)) *
          (∑ q ∈ Finset.range (n + 3), ((th q : ℝ) : ℂ) * e ((q : ℝ) * α)) *
          (∑ j ∈ Finset.range 3, e (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)))
      let Q : ℕ := Nat.log 2 (n + 2) ^ 2
      let Maj : Set ℝ := {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)};
      (∑ p ∈ I, ∑ j ∈ Finset.range 3,
          th p * (if Nat.Coprime (n + 2 * j - 2 - p) 30 then (15 / 4 : ℝ) else 0)) ≤
        2 * (∫ α in (0 : ℝ)..1, Maj.indicator F α).re + ε * n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      let th : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0
      let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let I : Finset ℕ := (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p)
      let F : ℝ → ℂ := fun α =>
        (∑ p ∈ I, ((th p : ℝ) : ℂ) * e ((p : ℝ) * α)) *
          (∑ q ∈ Finset.range (n + 3), ((th q : ℝ) : ℂ) * e ((q : ℝ) * α)) *
          (∑ j ∈ Finset.range 3, e (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)))
      let Q : ℕ := Nat.log 2 (n + 2) ^ 2
      let Maj : Set ℝ := {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)};
      -(ε * n) ≤ (∫ α in (0 : ℝ)..1, Set.indicator (Maj)ᶜ F α).re) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x7 ∈ Finset.range (x4 + (1 : ℕ)) with (3 : ℕ) * x7 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x7, ∑ x8 ∈ Finset.range (3 : ℕ), (if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ)) * if Nat.Prime (x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) then Real.log ↑(x4 + (2 : ℕ) * x8 - (2 : ℕ) - x7) else (0 : ℝ)) + x1 * ↑x4) := by
  obtain ⟨ee, hee⟩ : ∃ f : ℝ → ℂ, ∀ x : ℝ,
      f x = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  obtain ⟨th, hth⟩ : ∃ f : ℕ → ℝ, ∀ k : ℕ,
      f k = if Nat.Prime k then Real.log (k : ℝ) else 0 := ⟨_, fun _ => rfl⟩
  have orth : ∀ k : ℤ, (∫ α in (0 : ℝ)..1, ee ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [hee]
    · rw [show (if k = 0 then (1 : ℂ) else 0) = 0 from by simp [hk]]
      have hc : (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
        simp [hpi, hk', Complex.I_ne_zero]
      have hfun : (fun α : ℝ => ee ((k : ℝ) * α)) =
          fun α : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I) * (α : ℂ)) := by
        funext α
        rw [hee]
        congr 1
        push_cast
        ring
      rw [hfun, integral_exp_mul_complex hc]
      have h1 : Complex.exp (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
        have : 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * ((1 : ℝ) : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h1]
      simp
  have ee_add : ∀ a b : ℝ, ee a * ee b = ee (a + b) := by
    intro a b
    rw [hee, hee, hee, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ee_cont : ∀ k : ℝ, Continuous (fun α : ℝ => ee (k * α)) := by
    intro k
    simp only [hee]
    fun_prop
  have int3 : ∀ (A B C : Finset ℕ) (c : ℕ → ℕ → ℕ → ℂ) (k : ℕ → ℕ → ℕ → ℤ),
      (∫ α in (0 : ℝ)..1, ∑ i ∈ A, ∑ j ∈ B, ∑ l ∈ C, c i j l * ee ((k i j l : ℝ) * α)) =
        ∑ i ∈ A, ∑ j ∈ B, ∑ l ∈ C, c i j l * (if k i j l = 0 then 1 else 0) := by
    intro A B C c k
    have hc : ∀ i j l, Continuous (fun α : ℝ => c i j l * ee ((k i j l : ℝ) * α)) :=
      fun i j l => continuous_const.mul (ee_cont _)
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro l _
          rw [intervalIntegral.integral_const_mul, orth]
        · intro l _
          exact (hc i j l).intervalIntegrable _ _
      · intro j _
        exact (continuous_finsetSum _ (fun l _ => hc i j l)).intervalIntegrable _ _
    · intro i _
      exact (continuous_finsetSum _ (fun j _ => continuous_finsetSum _
        (fun l _ => hc i j l))).intervalIntegrable _ _
  have key : ∀ n : ℕ, 6 ≤ n →
      (∫ α in (0 : ℝ)..1,
        (∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
            ((th p : ℝ) : ℂ) * ee ((p : ℝ) * α)) *
          (∑ q ∈ Finset.range (n + 3), ((th q : ℝ) : ℂ) * ee ((q : ℝ) * α)) *
          (∑ j ∈ Finset.range 3, ee (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)))) =
        ((∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
            ∑ j ∈ Finset.range 3, th p * th (n + 2 * j - 2 - p) : ℝ) : ℂ) := by
    intro n hn
    set S := (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p) with hS
    have hexp : ∀ α : ℝ,
        (∑ p ∈ S, ((th p : ℝ) : ℂ) * ee ((p : ℝ) * α)) *
          (∑ q ∈ Finset.range (n + 3), ((th q : ℝ) : ℂ) * ee ((q : ℝ) * α)) *
          (∑ j ∈ Finset.range 3, ee (-(((n + 2 * j - 2 : ℕ) : ℝ) * α))) =
        ∑ j ∈ Finset.range 3, ∑ q ∈ Finset.range (n + 3), ∑ p ∈ S,
          (((th p * th q : ℝ)) : ℂ) *
            ee ((((p : ℤ) + q - ((n + 2 * j - 2 : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      have h1 : ee ((p : ℝ) * α) * ee ((q : ℝ) * α) * ee (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)) =
          ee ((((p : ℤ) + q - ((n + 2 * j - 2 : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
        rw [ee_add, ee_add]
        congr 1
        push_cast
        ring
      rw [← h1]
      push_cast
      ring
    simp_rw [hexp]
    rw [int3]
    push_cast
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro j hj
    have hpS := (Finset.mem_filter.mp hp).2
    have hj3 : j < 3 := Finset.mem_range.mp hj
    have hle : p ≤ n + 2 * j - 2 := by omega
    have hiff : ∀ q : ℕ, ((p : ℤ) + q - ((n + 2 * j - 2 : ℕ) : ℤ) = 0 ↔ q = n + 2 * j - 2 - p) := by
      intro q
      constructor
      · intro h; omega
      · intro h; subst h; push_cast [hle, Nat.cast_sub]; omega
    simp_rw [hiff]
    rw [Finset.sum_eq_single (n + 2 * j - 2 - p)]
    · simp
    · intro q _ hq
      simp [hq]
    · intro hq
      exfalso
      exact hq (Finset.mem_range.mpr (by omega))

  have maj_meas : ∀ n Q : ℕ,
      MeasurableSet {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)} := by
    intro n Q
    have h : {α : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q ∧
        |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)} =
        ⋃ q : ℕ, ⋃ a : ℕ, {α : ℝ | (1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q) ∧
          |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, and_assoc]
    rw [h]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    by_cases hP : (1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q)
    · have e : {α : ℝ | (1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q) ∧
          |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)} =
          {α : ℝ | |α - (a : ℝ) / q| ≤ (Q : ℝ) / ((q : ℝ) * n)} := by
        ext α
        exact ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩
      rw [e]
      exact measurableSet_le (f := fun α : ℝ => |α - (a : ℝ) / q|) (by fun_prop) measurable_const
    · simp [hP]

  have split_re : ∀ (F : ℝ → ℂ), Continuous F → ∀ (M : Set ℝ), MeasurableSet M →
      (∫ α in (0 : ℝ)..1, M.indicator F α).re + (∫ α in (0 : ℝ)..1, Mᶜ.indicator F α).re =
        (∫ α in (0 : ℝ)..1, F α).re := by
    intro F hF M hM
    have hI : IntervalIntegrable F MeasureTheory.volume 0 1 := hF.intervalIntegrable _ _
    have h1 : IntervalIntegrable (M.indicator F) MeasureTheory.volume 0 1 := ⟨hI.1.indicator hM, hI.2.indicator hM⟩
    have h2 : IntervalIntegrable (Mᶜ.indicator F) MeasureTheory.volume 0 1 :=
      ⟨hI.1.indicator hM.compl, hI.2.indicator hM.compl⟩
    rw [← Complex.add_re, ← intervalIntegral.integral_add h1 h2]
    congr 2
    funext α
    exact Set.indicator_self_add_compl_apply M F α

  have FF_cont : ∀ n : ℕ, Continuous (fun α : ℝ =>
      (∑ p ∈ (Finset.range (n + 1)).filter (fun p => 3 * p ≤ 2 * n ∧ 2 * n ≤ 6 * p),
          ((th p : ℝ) : ℂ) * ee ((p : ℝ) * α)) *
        (∑ q ∈ Finset.range (n + 3), ((th q : ℝ) : ℂ) * ee ((q : ℝ) * α)) *
        (∑ j ∈ Finset.range 3, ee (-(((n + 2 * j - 2 : ℕ) : ℝ) * α)))) := by
    intro n
    simp only [hee]
    fun_prop
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 4) (by linarith)
  refine ⟨max (max N₁ N₂) 6, ?_⟩
  intro n hn hEven
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn6 : 6 ≤ n := le_trans (le_max_right _ _) hn
  have hA := hN₁ n hn₁ hEven
  have hB := hN₂ n hn₂ hEven
  have hR := split_re _ (FF_cont n) _ (maj_meas n (Nat.log 2 (n + 2) ^ 2))
  rw [key n hn6, Complex.ofReal_re] at hR
  dsimp only at hA hB
  simp only [← hee, ← hth] at hA hB ⊢
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

