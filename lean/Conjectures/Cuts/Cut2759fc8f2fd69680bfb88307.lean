import Conjectures.Cuts.Taskdf66078f0d38b0a329672618

/-
Cut of L-goldbach-cut-edeb65225b6a00446482c400 (one-sided minor arc control) into an exact
orthogonality identity and an arithmetic lower bound, using the verified two-sided major arc
approximation proved for L-goldbach-cut-df66078f0d38b0a329672618 (SaladDay, built on the
Siegel-Walfisz formalization in Conjectures.Goldbach.MajorFixed144).

Write R(n) for the sum over j < 3 and x in I of th(x) th(n + 2j - 2 - x), the weighted count of
representations of the three targets with the first prime in the central window. The minor arc
integral is Re int F minus the major arc integral. Child 1 gives Re int F = R(n). The imported
verified estimate gives the major arc integral at most Re int Fs + o(n). Child 2 gives
R(n) at least Re int Fs - o(n). So, modulo verified results, the minor arc statement is
equivalent to the arithmetic child 2, which no longer mentions arcs or the circle integral of F.
-/

-- child 1 zh: 正交恒等式（精确计算）：对所有 n ≥ 6，Re∫₀¹ S(α)T(α)K(α) dα = Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x)，其中 θ(k) = [k 素数]·log k。展开三重和后用 ∫₀¹ e(kα)dα = [k=0]；对 x ∈ I（n/3 ≤ x ≤ 2n/3）恰有一个 y = n+2j−2−x 落在 [0, n+2] 中。
-- child 1 en: Orthogonality identity (an exact computation): for every n ≥ 6, Re∫₀¹ S(α)T(α)K(α) dα = Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x), where θ(k) = [k prime]·log k. Expand the triple sum and use ∫₀¹ e(kα)dα = [k=0]; for x ∈ I (n/3 ≤ x ≤ 2n/3) exactly one y = n+2j−2−x lies in [0, n+2].
-- child 2 zh: 三目标加权表示数下界（算术核心）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ Fs ≤ Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x) + ε·n，其中 Fs 是 q ≤ Q = (log₂(n+2))² 的主弧模型（与 df66078f 相同）。由已核验的恒等式，Re∫₀¹ Fs 是带 Dirichlet 核权重的截断奇异级数乘 |I|，所以这是三目标的 Hardy–Littlewood 型下界，不再涉及弧或圆周积分。
-- child 2 en: Lower bound for weighted representations of three targets (the arithmetic core): for every ε>0 and every large even n, Re∫₀¹ Fs ≤ Σ_{j<3} Σ_{x∈I} θ(x)θ(n+2j−2−x) + ε·n, where Fs is the major arc model with q ≤ Q = (log₂(n+2))² (the same as in df66078f). By verified identities Re∫₀¹ Fs is a truncated singular series with Dirichlet kernel weights times |I|, so this is a Hardy–Littlewood type lower bound for three targets that no longer mentions arcs or the circle integral.

theorem Conjectures.Cuts.Cut2759fc8f2fd69680bfb88307
    (h₁ : (∀ (x4 : ℕ), (6 : ℕ) ≤ x4 →
        have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));
        (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x10 x13).re = ∑ x14 ∈ Finset.range (3 : ℕ), ∑ x15 ∈ x9, x7 x15 * x7 (x4 + (2 : ℕ) * x14 - (2 : ℕ) - x15)))
    (h₂ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
        have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.Icc (1 : ℕ) x11, ∑ x15 ∈ Finset.range (x14 + (1 : ℕ)) with x15.Coprime x14, if |x13 - ↑x15 / ↑x14| ≤ ↑x11 / (↑x14 * ↑x4) then ((↑(ArithmeticFunction.moebius x14) ^ (2 : ℕ) / ↑x14.totient ^ (2 : ℕ) * ∑ x16 ∈ x9, x8 (↑x16 * (x13 - ↑x15 / ↑x14))) * ∑ x16 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x16 * (x13 - ↑x15 / ↑x14))) * ∑ x16 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x16 - (2 : ℕ)) * x13)) else (0 : ℂ);
        (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x13 x14).re ≤ ∑ x14 ∈ Finset.range (3 : ℕ), ∑ x15 ∈ x9, x7 x15 * x7 (x4 + (2 : ℕ) * x14 - (2 : ℕ) - x15) + x1 * ↑x4)) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));             have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};             -(x1 * ↑x4) ≤ (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x12ᶜ.indicator x10 x13).re) := by
  intro ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by linarith)
  obtain ⟨N₃, hN₃⟩ := Conjectures.Cuts.Taskdf66078f0d38b0a329672618_aux.main (ε / 2) (by linarith)
  refine ⟨max (max N₂ N₃) 6, ?_⟩
  intro n hn hev
  have hA := h₁ n (le_trans (le_max_right _ _) hn)
  have hB := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) hev
  have hC := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  dsimp only at hA hB ⊢
  have hmeas : ∀ (R : ℕ) (r : ℕ → ℝ), MeasurableSet {α : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ R ∧
      a ≤ q ∧ a.Coprime q ∧ |α - ↑a / ↑q| ≤ r q} := by
    intro R r
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    simp only [Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_le
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const))))
  have key : ∀ (F G : ℝ → ℂ) (M : Set ℝ) (R e₁ e₂ c : ℝ), Continuous F → MeasurableSet M →
      (∫ α in (0 : ℝ)..(1 : ℝ), F α).re = R →
      (∫ α in (0 : ℝ)..(1 : ℝ), G α).re ≤ R + e₁ →
      ‖(∫ α in (0 : ℝ)..(1 : ℝ), G α) - ∫ α in (0 : ℝ)..(1 : ℝ), M.indicator F α‖ ≤ e₂ →
      c ≤ -e₁ - e₂ →
      c ≤ (∫ α in (0 : ℝ)..(1 : ℝ), Mᶜ.indicator F α).re := by
    intro F G M R e₁ e₂ c hF hM h1 h2 h3 h4
    have hint := hF.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi : IntervalIntegrable (M.indicator F) MeasureTheory.volume 0 1 :=
      ⟨hint.1.indicator hM, hint.2.indicator hM⟩
    have hre := Complex.re_le_norm ((∫ α in (0 : ℝ)..(1 : ℝ), M.indicator F α) -
      ∫ α in (0 : ℝ)..(1 : ℝ), G α)
    rw [norm_sub_rev] at hre
    have hsub : Mᶜ.indicator F = fun α => F α - M.indicator F α := by
      funext α
      rw [Set.indicator_compl]
      rfl
    rw [hsub, intervalIntegral.integral_sub hint hi, Complex.sub_re]
    rw [Complex.sub_re] at hre
    linarith
  refine key _ _ _ _ (ε / 2 * n) (ε / 2 * n) _ ?_ (hmeas _ _) hA hB hC ?_
  · fun_prop
  · linarith
