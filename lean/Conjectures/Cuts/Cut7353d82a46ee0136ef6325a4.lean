import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Cut of L-goldbach-cut-edeb65225b6a00446482c400 (one-sided minor arc control).

Enlarge the major arcs from Q = (log₂(n+2))² to Q' = (log₂(n+2))⁴ (same Farey shape, radius
Q'/(qn)). Since 𝔐 ⊆ 𝔐', the minor arc integral splits as the integral over the intermediate
region 𝔐' minus 𝔐 plus the integral over the deep minor arcs, the complement of 𝔐'. On the
intermediate region the prime product F is compared with the model Fs' built from 𝔐' (the same
shape as the major arc model of the parent route, with Q' in place of Q).
-/

-- child 1 zh: 中间弧上的素数到模型逼近（Siegel–Walfisz 型，单侧）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ 1_{𝔐'∖𝔐} Fs' ≤ Re∫₀¹ 1_{𝔐'∖𝔐} F + ε·n，其中 𝔐' 是 q ≤ Q' = (log₂(n+2))⁴、半径 Q'/(qn) 的主弧，Fs' 是 𝔐' 上的模型（每段弧上 S、T 换成 (μ(q)/φ(q)) 乘窗口内全部整数的指数和）。q 只到 log 的幂，Siegel–Walfisz 给出每段弧上 n·exp(−c√log n) 量级的逐点误差，𝔐' 总测度至多 2Q'²/n，故误差为 o(n)。
-- child 1 en: Prime to model approximation on the intermediate arcs (Siegel–Walfisz type, one-sided): for every ε>0 and every large even n, Re∫₀¹ 1_{𝔐'∖𝔐} Fs' ≤ Re∫₀¹ 1_{𝔐'∖𝔐} F + ε·n, where 𝔐' are the Farey arcs with q ≤ Q' = (log₂(n+2))⁴ and radius Q'/(qn), and Fs' is the model on 𝔐' (on each arc S and T are replaced by (μ(q)/φ(q)) times the unweighted integer sums). Since q is at most a power of log n, Siegel–Walfisz gives pointwise errors of size n·exp(−c√log n) on each arc, and 𝔐' has measure at most 2Q'²/n, so the error is o(n).
-- child 2 zh: 中间弧上模型的贡献（初等，不含素数）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ 1_{𝔐'∖𝔐} Fs' ≥ −ε·n。按 Ramanujan 和展开，它等于 |I| 乘两个截断奇异级数之差 Σ_j [Σ_{q≤Q'} c_q(m_j)μ²/φ² K(Q'/q) − Σ_{q≤Q} c_q(m_j)μ²/φ² K(Q/q)]（K 为 Dirichlet 核权重，取值约在 0.96 到 1.15），数值上负部为 O(1/log Q)。
-- child 2 en: Model contribution of the intermediate arcs (elementary, no primes): for every ε>0 and every large even n, Re∫₀¹ 1_{𝔐'∖𝔐} Fs' ≥ −ε·n. Expanding with Ramanujan sums, it is |I| times a difference of two truncated singular series, Σ_j [Σ_{q≤Q'} c_q(m_j)μ²/φ² K(Q'/q) − Σ_{q≤Q} c_q(m_j)μ²/φ² K(Q/q)] with Dirichlet kernel weights K (about 0.96 to 1.15); numerically its negative part is O(1/log Q).
-- child 3 zh: 深次弧单侧控制（核心）：对每个 ε>0，充分大的偶数 n 满足 Re∫₀¹ 1_{𝔐'ᶜ} F ≥ −ε·n，即在更大主弧 𝔐'（q ≤ (log₂(n+2))⁴）之外，三目标积分的负贡献为 o(n)。这是剩下的二元次弧障碍。
-- child 3 en: One-sided control on the deep minor arcs (the core): for every ε>0 and every large even n, Re∫₀¹ 1_{𝔐'ᶜ} F ≥ −ε·n, so outside the larger major arcs 𝔐' (q ≤ (log₂(n+2))⁴) the three-target integral has at most an o(n) negative real part. This is what remains of the binary minor arc obstacle.

theorem Conjectures.Cuts.Cut7353d82a46ee0136ef6325a4
    (h₁ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));
        have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
        have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};
        have x15 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (4 : ℕ);
        have x16 : Set ℝ := {x16 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x15 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x16 - ↑x14 / ↑x13| ≤ ↑x15 / (↑x13 * ↑x4)};
        have x17 : ℝ → ℂ := fun (x17 : ℝ) => ∑ x13 ∈ Finset.Icc (1 : ℕ) x15, ∑ x14 ∈ (Finset.range (x13 + (1 : ℕ))).filter (fun x14 => x14.Coprime x13),
          if |x17 - ↑x14 / ↑x13| ≤ ↑x15 / (↑x13 * ↑x4) then
            (((ArithmeticFunction.moebius x13 : ℤ) : ℂ) ^ (2 : ℕ) / ((Nat.totient x13 : ℕ) : ℂ) ^ (2 : ℕ)) *
              (∑ x18 ∈ x9, x8 (↑x18 * (x17 - ↑x14 / ↑x13))) * (∑ x18 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x18 * (x17 - ↑x14 / ↑x13))) *
              (∑ x18 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x18 - (2 : ℕ)) * x17)))
          else 0;
        (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x16 \ x12).indicator x17 x13).re ≤ (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x16 \ x12).indicator x10 x13).re + x1 * ↑x4))
    (h₂ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);
        have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};
        have x15 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (4 : ℕ);
        have x16 : Set ℝ := {x16 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x15 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x16 - ↑x14 / ↑x13| ≤ ↑x15 / (↑x13 * ↑x4)};
        have x17 : ℝ → ℂ := fun (x17 : ℝ) => ∑ x13 ∈ Finset.Icc (1 : ℕ) x15, ∑ x14 ∈ (Finset.range (x13 + (1 : ℕ))).filter (fun x14 => x14.Coprime x13),
          if |x17 - ↑x14 / ↑x13| ≤ ↑x15 / (↑x13 * ↑x4) then
            (((ArithmeticFunction.moebius x13 : ℤ) : ℂ) ^ (2 : ℕ) / ((Nat.totient x13 : ℕ) : ℂ) ^ (2 : ℕ)) *
              (∑ x18 ∈ x9, x8 (↑x18 * (x17 - ↑x14 / ↑x13))) * (∑ x18 ∈ Finset.range (x4 + (3 : ℕ)), x8 (↑x18 * (x17 - ↑x14 / ↑x13))) *
              (∑ x18 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x18 - (2 : ℕ)) * x17)))
          else 0;
        -(x1 * ↑x4) ≤ (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x16 \ x12).indicator x17 x13).re))
    (h₃ : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 →
        have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);
        have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);
        have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};
        have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));
        have x15 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (4 : ℕ);
        have x16 : Set ℝ := {x16 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x15 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x16 - ↑x14 / ↑x13| ≤ ↑x15 / (↑x13 * ↑x4)};
        -(x1 * ↑x4) ≤ (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x16ᶜ.indicator x10 x13).re)) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℕ → ℝ := fun (x7 : ℕ) => if Nat.Prime x7 then Real.log ↑x7 else (0 : ℝ);             have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x8) * Complex.I);             have x9 : Finset ℕ := {x9 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x9 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x9};             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ((∑ x11 ∈ x9, ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (x4 + (3 : ℕ)), ↑(x7 x11) * x8 (↑x11 * x10)) * ∑ x11 ∈ Finset.range (3 : ℕ), x8 (-(↑(x4 + (2 : ℕ) * x11 - (2 : ℕ)) * x10));             have x11 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x12 : Set ℝ := {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ x11 ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ ↑x11 / (↑x13 * ↑x4)};             -(x1 * ↑x4) ≤ (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), x12ᶜ.indicator x10 x13).re) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 3) (by linarith)
  obtain ⟨N₃, hN₃⟩ := h₃ (ε / 3) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn hev
  have hA := hN₁ n (le_trans (le_max_left _ _) hn) hev
  have hB := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) hev
  have hC := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) hev
  dsimp only at hA hB hC ⊢
  have hmeas : ∀ (R : ℕ) (r : ℕ → ℝ), MeasurableSet {α : ℝ | ∃ (q : ℕ) (a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ R ∧
      a ≤ q ∧ a.Coprime q ∧ |α - ↑a / ↑q| ≤ r q} := by
    intro R r
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
    simp only [Set.ofPred_and]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_le
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const))))
  have key : ∀ (F : ℝ → ℂ) (M M' : Set ℝ) (c c₁ c₂ : ℝ), Continuous F → MeasurableSet M →
      MeasurableSet M' → M ⊆ M' →
      c₁ ≤ (∫ α in (0 : ℝ)..(1 : ℝ), (M' \ M).indicator F α).re →
      c₂ ≤ (∫ α in (0 : ℝ)..(1 : ℝ), M'ᶜ.indicator F α).re → c ≤ c₁ + c₂ →
      c ≤ (∫ α in (0 : ℝ)..(1 : ℝ), Mᶜ.indicator F α).re := by
    intro F M M' c c₁ c₂ hF hM hM' hsub h1 h2 h3
    have hint := hF.intervalIntegrable (μ := MeasureTheory.volume) 0 1
    have hi : ∀ S : Set ℝ, MeasurableSet S → IntervalIntegrable (S.indicator F) MeasureTheory.volume 0 1 :=
      fun S hS => ⟨hint.1.indicator hS, hint.2.indicator hS⟩
    have hpt : Mᶜ.indicator F = fun α => (M' \ M).indicator F α + M'ᶜ.indicator F α := by
      funext α
      by_cases ha : α ∈ M
      · have hb : α ∈ M' := hsub ha
        simp [Set.indicator, ha, hb]
      · by_cases hb : α ∈ M'
        · simp [Set.indicator, ha, hb]
        · simp [Set.indicator, ha, hb]
    rw [hpt, intervalIntegral.integral_add (hi _ (hM'.diff hM)) (hi _ hM'.compl), Complex.add_re]
    linarith
  refine key _ _ _ _ (-(ε / 3 * n) - ε / 3 * n) (-(ε / 3 * n)) ?_ (hmeas _ _) (hmeas _ _) ?_ ?_ hC ?_
  · fun_prop
  · intro α hα
    obtain ⟨q, a, h1, h2, h3, h4, h5⟩ := hα
    have hk : Nat.log 2 (n + 2) ^ 2 ≤ Nat.log 2 (n + 2) ^ 4 := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 (n + 2)) with h | h
      · simp [h]
      · exact Nat.pow_le_pow_right h (by norm_num)
    refine ⟨q, a, h1, le_trans h2 hk, h3, h4, le_trans h5 ?_⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hk
  · linarith
  · linarith
