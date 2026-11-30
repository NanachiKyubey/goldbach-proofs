import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-
Cut of L-goldbach-cut-63f7e443dc7a0d261f07be92, the integer side M̃(n) ≤ 2 Re ∫ Fs + ε n,
into an exact evaluation of the arc integral and the weighted singular series bound.

Fs is a finite sum over arcs, so the integral splits arc by arc without any disjointness.
Substituting β = α - a/q on each arc, the factor K(a/q + β) separates into
e(-(n + 2j - 2) a/q) e(-(n + 2j - 2) β); summing over a gives the Ramanujan sum
c_q(n + 2j - 2) = Σ_{0 ≤ a < q, gcd(a, q) = 1} e(-(n + 2j - 2) a/q). For q = 1 the two half arcs at
0/1 and 1/1 join into one arc by periodicity.
-/

-- child 1 zh: 弧积分的精确求值（恒等式）：对充分大的 n，∫₀¹ Fs = Σ_{q≤Q} (μ(q)²/φ(q)²) Σ_{j=0,1,2} c_q(n+2j−2) · ∫_{−Q/(qn)}^{Q/(qn)} V_I(β) V(β) e(−(n+2j−2)β) dβ，其中 c_q(m) = Σ_{0≤a<q, (a,q)=1} e(−ma/q) 是 Ramanujan 和。证明只需按弧拆开积分、平移变量，并在 q=1 时用周期性拼接两个半弧，无需弧互不相交。
-- child 1 en: Exact evaluation of the arc integral (an identity): for every large n, ∫₀¹ Fs = Σ_{q≤Q} (μ(q)²/φ(q)²) Σ_{j=0,1,2} c_q(n+2j−2) · ∫_{−Q/(qn)}^{Q/(qn)} V_I(β) V(β) e(−(n+2j−2)β) dβ, where c_q(m) = Σ_{0≤a<q, (a,q)=1} e(−ma/q) is the Ramanujan sum. The proof splits the integral arc by arc, shifts the variable, and for q=1 joins the two half arcs by periodicity; no disjointness of the arcs is needed.
-- child 2 zh: 加权奇异级数下界（算术核心）：对每个 ε>0，充分大的偶数 n 满足 M̃(n) ≤ 2·Re R + ε·n，R 是上式右边。R 中 β 积分等于 Σ_{x,y} sin(2πδ(x+y−m))/(π(x+y−m))，是对中心窗长度的 Dirichlet 核加权，权重均为正；c_q(m) = Σ_{d|(q,m)} d μ(q/d)。
-- child 2 en: Weighted singular series bound (the arithmetic core): for every ε>0 and every large even n, M̃(n) ≤ 2·Re R + ε·n, with R the right side above. The β integral in R equals Σ_{x,y} sin(2πδ(x+y−m))/(π(x+y−m)), a positive Dirichlet kernel weighting of the window length, and c_q(m) = Σ_{d|(q,m)} d μ(q/d).

theorem Conjectures.Cuts.Cuta9d53cb3d3b6062f35127005
    (h₁ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      have e : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have Fs : ℝ → ℂ := fun (α : ℝ) => ∑ q ∈ Finset.Icc (1 : ℕ) Q, ∑ a ∈ Finset.range (q + (1 : ℕ)) with a.Coprime q,
        if |α - ↑a / ↑q| ≤ ↑Q / (↑q * ↑n) then
          ((↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ) * ∑ x ∈ I, e (↑x * (α - ↑a / ↑q))) *
            ∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * (α - ↑a / ↑q))) *
            ∑ j ∈ Finset.range (3 : ℕ), e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * α))
        else (0 : ℂ);
      have R : ℂ := ∑ q ∈ Finset.Icc (1 : ℕ) Q, (↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
        ∑ j ∈ Finset.range (3 : ℕ),
          (∑ a ∈ Finset.range q with a.Coprime q, e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * ↑a / ↑q))) *
          ∫ β in (-(↑Q / (↑q * ↑n)) : ℝ)..(↑Q / (↑q * ↑n)),
            (∑ x ∈ I, e (↑x * β)) * (∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * β)) *
              e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * β));
      (∫ α in (0 : ℝ)..(1 : ℝ), Fs α) = R)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      have e : ℝ → ℂ := fun (x : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x) * Complex.I);
      have I : Finset ℕ := {p ∈ Finset.range (n + (1 : ℕ)) | (3 : ℕ) * p ≤ (2 : ℕ) * n ∧ (2 : ℕ) * n ≤ (6 : ℕ) * p};
      have Q : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ);
      have R : ℂ := ∑ q ∈ Finset.Icc (1 : ℕ) Q, (↑(ArithmeticFunction.moebius q) ^ (2 : ℕ) / ↑q.totient ^ (2 : ℕ)) *
        ∑ j ∈ Finset.range (3 : ℕ),
          (∑ a ∈ Finset.range q with a.Coprime q, e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * ↑a / ↑q))) *
          ∫ β in (-(↑Q / (↑q * ↑n)) : ℝ)..(↑Q / (↑q * ↑n)),
            (∑ x ∈ I, e (↑x * β)) * (∑ y ∈ Finset.range (n + (3 : ℕ)), e (↑y * β)) *
              e (-(↑(n + (2 : ℕ) * j - (2 : ℕ)) * β));
      (∑ x ∈ I, ∑ j ∈ Finset.range (3 : ℕ), (if x.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (n + (2 : ℕ) * j - (2 : ℕ) - x).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤
        (2 : ℝ) * R.re + ε * ↑n) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ (x4 : ℕ),         x3 ≤ x4 →           Even x4 →             have x7 : ℝ → ℂ := fun (x7 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x7) * Complex.I);             have x8 : Finset ℕ := {x8 ∈ Finset.range (x4 + (1 : ℕ)) | (3 : ℕ) * x8 ≤ (2 : ℕ) * x4 ∧ (2 : ℕ) * x4 ≤ (6 : ℕ) * x8};             have x9 : ℕ := Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ);             have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ Finset.Icc (1 : ℕ) x9, ∑ x12 ∈ Finset.range (x11 + (1 : ℕ)) with x12.Coprime x11, if |x10 - ↑x12 / ↑x11| ≤ ↑x9 / (↑x11 * ↑x4) then ((↑(ArithmeticFunction.moebius x11) ^ (2 : ℕ) / ↑x11.totient ^ (2 : ℕ) * ∑ x13 ∈ x8, x7 (↑x13 * (x10 - ↑x12 / ↑x11))) * ∑ x13 ∈ Finset.range (x4 + (3 : ℕ)), x7 (↑x13 * (x10 - ↑x12 / ↑x11))) * ∑ x13 ∈ Finset.range (3 : ℕ), x7 (-(↑(x4 + (2 : ℕ) * x13 - (2 : ℕ)) * x10)) else (0 : ℂ);             (∑ x11 ∈ x8, ∑ x12 ∈ Finset.range (3 : ℕ), (if x11.Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) * if (x4 + (2 : ℕ) * x12 - (2 : ℕ) - x11).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ (2 : ℝ) * (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x10 x11).re + x1 * ↑x4) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn hEven
  have hA := hN₁ n (le_trans (le_max_left _ _) hn)
  have hB := hN₂ n (le_trans (le_max_right _ _) hn) hEven
  dsimp only at hA hB ⊢
  rw [hA]
  exact hB
