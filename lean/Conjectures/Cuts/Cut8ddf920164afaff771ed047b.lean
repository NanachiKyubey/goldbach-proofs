import Mathlib

open MeasureTheory ProbabilityTheory

-- child 1 en: For independent Bernoulli choices and arbitrary finite neighborhoods, bound the probability that the sum of exponential penalties exceeds a positive threshold by its incidence-weighted tuple moment divided by the threshold power.
-- child 1 zh: 对独立伯努利抽样及任意有限邻域，把指数权总和越过正阈值的概率以上界表示为按各坐标出现次数加权的有序元组矩除以阈值的对应幂。
-- child 2 en: For some sampling intensity, threshold constant and integer moment orders, the normalized deterministic tuple masses are summable over all admissible Goldbach windows. Repeated targets retain their full multiplicities.
-- child 2 zh: 选取固定抽样强度、阈值常数及随起点变化的矩阶，使所有容许哥德巴赫短窗上的归一化确定性元组质量可求和；重复目标按实际重数计。

theorem Conjectures.Cuts.Cut8ddf920164afaff771ed047b
    (tail : ∀ (w : ℕ → Set.Icc (0 : ℝ) 1) (S W : Finset ℕ)
      (D : ℕ → Finset ℕ), (∀ n ∈ W, D n ⊆ S) → ∀ (r : ℕ) (z : ℝ), 0 < z →
      (Measure.infinitePi (fun p => bernoulliMeasure true false (w p)))
        {u : ℕ → Bool | z < ∑ n ∈ W,
          Real.exp (-(((D n).filter (fun p => u p = true)).card : ℝ))} ≤
      ENNReal.ofReal ((∑ v : Fin r → ↥W, ∏ p ∈ S,
        (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
          (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)))) / z^r))
    (arithmetic : ∃ K A : ℝ, 0 < K ∧ 0 < A ∧ ∃ order : ℕ → ℕ,
    let w := fun (p : ℕ) => Set.projIcc (0 : ℝ) 1 zero_le_one
      (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))
    let D := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
    (∑' i : ℕ × ℕ,
      if 2 ≤ i.1 ∧ i.1 ≤ i.2^2 ∧ i.2 ≤ i.1 then
        let W := (Finset.Ioc i.1 (i.1+i.2)).filter Even
        let S := Finset.Icc 1 (i.1+i.2)
        let r := order i.1
        ENNReal.ofReal ((∑ v : Fin r → ↥W, ∏ p ∈ S,
        (1 - (w p : ℝ) + (w p : ℝ) * Real.exp
          (-(∑ j : Fin r, if p ∈ D (v j) then (1 : ℝ) else 0)))) /
          (A * (i.2 : ℝ) / (Real.log (i.1 : ℝ))^3)^r)
      else 0) ≠ ⊤) : (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ᵐ (x2 : ℕ → Bool) ∂MeasureTheory.Measure.infinitePi fun (x2 : ℕ) => ProbabilityTheory.bernoulliMeasure Bool.true Bool.false (Set.projIcc (0 : ℝ) (1 : ℝ) zero_le_one (x1 * Real.log (↑x2 : ℝ) * Real.log (Real.log (↑x2 : ℝ)) / (↑x2 : ℝ))),       ∃ (x3 : ℝ),         (0 : ℝ) < x3 ∧           ∃ (x4 : ℕ),             ∀ (x5 : ℕ),               x4 ≤ x5 →                 ∀ (x7 : ℕ),                   x5 ≤ x7 ^ (2 : ℕ) →                     x7 ≤ x5 →                       have x10 : ℕ → ℕ := fun (x10 : ℕ) => {x11 ∈ Finset.Icc (1 : ℕ) x10 | (Nat.Prime x11 ∧ x2 x11 = Bool.true) ∧ Nat.Prime (x10 - x11)}.card;                       ∑ x11 ∈ Finset.Ioc x5 (x5 + x7) with Even x11, Real.exp (-(↑(x10 x11) : ℝ)) ≤ x3 * (↑x7 : ℝ) / Real.log (↑x5 : ℝ) ^ (3 : ℕ)) := by
  classical
  obtain ⟨K,A,hK,hA,order,hsum⟩ := arithmetic
  let w := fun (p : ℕ) => Set.projIcc (0 : ℝ) 1 zero_le_one
      (K * Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) / (p : ℝ))
  let P := Measure.infinitePi (fun p => bernoulliMeasure true false (w p))
  let D := fun n : ℕ => (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
  let wins := fun X H : ℕ => (Finset.Ioc X (X+H)).filter Even
  let total (u : ℕ → Bool) (X H : ℕ) := ∑ n ∈ wins X H,
    Real.exp (-(((D n).filter (fun p => u p = true)).card : ℝ))
  let level (X H : ℕ) := A * (H : ℝ) / (Real.log (X : ℝ))^3
  let bad (i : ℕ × ℕ) : Set (ℕ → Bool) :=
    if 2 ≤ i.1 ∧ i.1 ≤ i.2^2 ∧ i.2 ≤ i.1 then
      {u | level i.1 i.2 < total u i.1 i.2} else ∅
  have rare : ∑' i, P (bad i) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hsum
    apply tsum_le_tsum
    rintro ⟨X,H⟩
    by_cases hv : 2 ≤ X ∧ X ≤ H^2 ∧ H ≤ X
    · have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hH : 0 < H := by
        cases H with
        | zero => have h := hv.2.1; simp at h; omega
        | succ k => exact Nat.succ_pos k
      have hz : 0 < level X H := by dsimp [level]; positivity
      have hsub : ∀ n ∈ wins X H, D n ⊆ Finset.Icc 1 (X+H) := by
        intro n hn p hp
        have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
        have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨hp'.1, hp'.2.trans hn'⟩
      simpa only [bad, ite_eq_left hv] using
        tail w (Finset.Icc 1 (X+H)) (wins X H) D hsub (order X) (level X H) hz
    · simp [bad, hv]
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_finite_setOfPred_mem rare] with u hu
  obtain ⟨B, hB⟩ := (hu.image Prod.fst).bddAbove
  refine ⟨A, hA, max 2 (B+1), ?_⟩
  intro X hX H hlow hhigh
  have hv : 2 ≤ X ∧ X ≤ H^2 ∧ H ≤ X := ⟨(le_max_left ..).trans hX,hlow,hhigh⟩
  have safe : total u X H ≤ level X H := by
    by_contra! h
    have hit : u ∈ bad (X,H) := by simpa [bad, hv] using h
    have hXB : X ≤ B := hB ⟨(X,H),hit,rfl⟩
    omega
  simpa only [total, wins, D, Finset.filter_filter, and_assoc, and_comm, and_left_comm,
    level] using safe
