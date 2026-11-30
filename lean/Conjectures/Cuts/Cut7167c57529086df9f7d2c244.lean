import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic

theorem Conjectures.Cuts.Cut7167c57529086df9f7d2c244
    -- child 1 zh: 组合恒等式：对任意三元组族，按奇数阶截断的 Bonferroni 容斥和精确等于无坏三元组子集个数减去超阈值子集的二项超额缺陷和。
    -- child 1 en: Combinatorial identity: for any family of triples on Fin p x Fin 4, the odd-order truncated Bonferroni sum equals the number of triple-free m-subsets minus the binomial excess defect over subsets exceeding the threshold.
    (hBonf : ∀ (p m k : ℕ)
      (E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4)),
      m ≤ 4 * p →
      (∑ F ∈ E.powerset with F.card ≤ 2 * k + 1,
        (-1 : ℤ) ^ F.card *
          (let u : ℕ := (F.biUnion fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin p × Fin 4))).card;
           if u ≤ m then (((4 * p - u).choose (m - u)) : ℤ) else (0 : ℤ))) =
      ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
        let b : ℕ := (E.filter fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S).card;
        if b = 0 then (1 : ℤ)
        else if b ≤ 2 * k + 1 then (0 : ℤ)
        else -(((b - 1).choose (2 * k + 1)) : ℤ))
    -- child 2 zh: 几何主导界：对无界素数与四条平移抛物线，存在规模至少为 (3/2+d)p 的子集大小与奇数截断阶，使无共线三元组的 m 元子集数严格大于超阈值子集的二项超额缺陷和。
    -- child 2 en: Geometric dominance: along unbounded primes and four shifted parabolas, there exist m >= (3/2+d)p and an odd truncation order 2k+1 such that collinear-free m-subsets strictly outnumber the excess binomial defect over subsets with more than 2k+1 collinear triples.
    (hGeom : ∃ (d : ℝ), (0 : ℝ) < d ∧
      ∀ (B : ℕ), ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
        ∃ (a b : ZMod p), a ≠ 0 ∧
          ∃ (c : Fin 4 → ZMod p), Function.Injective c ∧
            let pt : Fin p × Fin 4 → ℕ × ℕ := fun q =>
              (q.1.val, (a * (q.1.val : ZMod p) ^ 2 + b * (q.1.val : ZMod p) + c q.2).val);
            let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4) :=
              Finset.univ.filter fun t =>
                t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                (((pt t.2.1).1 : ℤ) - (pt t.1).1) * (((pt t.2.2).2 : ℤ) - (pt t.1).2) =
                (((pt t.2.1).2 : ℤ) - (pt t.1).2) * (((pt t.2.2).1 : ℤ) - (pt t.1).1);
            let U : Finset (Fin p × Fin 4) := Finset.univ;
            let cnt : Finset (Fin p × Fin 4) → ℕ := fun S =>
              (E.filter fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S).card;
            ∃ (m k : ℕ),
              ((3 / 2 : ℝ) + d) * (p : ℝ) ≤ (m : ℝ) ∧ m ≤ 4 * p ∧
              2 * (2 * k + 1) ≤ E.card ∧
              (0 : ℤ) <
                (((U.powersetCard m).filter fun S => cnt S = 0).card : ℤ) -
                ∑ S ∈ U.powersetCard m with 2 * k + 1 < cnt S,
                  (((cnt S - 1).choose (2 * k + 1)) : ℤ)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     have x7 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x7 : Fin x3 × Fin (4 : ℕ)) => (↑(↑x7.1 : ℕ) : ZMod x3);                     have x8 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x8 : Fin x3 × Fin (4 : ℕ)) => x4 * x7 x8 ^ (2 : ℕ) + x5 * x7 x8 + x6 x8.2;                     have x9 : Fin x3 × Fin (4 : ℕ) → ℕ × ℕ := fun (x9 : Fin x3 × Fin (4 : ℕ)) => ((↑x9.1 : ℕ), (x8 x9).val);                     let x10 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x10 x11 x12 : ℕ × ℕ) => ((↑x11.1 : ℤ) - (↑x10.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x10.2 : ℤ)) = ((↑x11.2 : ℤ) - (↑x10.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x10.1 : ℤ));                     have x11 : Finset ((Fin x3 × Fin (4 : ℕ)) × (Fin x3 × Fin (4 : ℕ)) × Fin x3 × Fin (4 : ℕ)) := {x11 : (Fin x3 × Fin (4 : ℕ)) × (Fin x3 × Fin (4 : ℕ)) × Fin x3 × Fin (4 : ℕ) | x11.1 ≠ x11.2.1 ∧ x11.1 ≠ x11.2.2 ∧ x11.2.1 ≠ x11.2.2 ∧ x10 (x9 x11.1) (x9 x11.2.1) (x9 x11.2.2)};                     ∃ (x12 : ℕ) (x13 : ℕ),                       ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x12 : ℝ) ∧                         (2 : ℕ) * ((2 : ℕ) * x13 + (1 : ℕ)) ≤ x11.card ∧                           (0 : ℤ) <                             ∑ x14 ∈ x11.powerset with x14.card ≤ (2 : ℕ) * x13 + (1 : ℕ),                               (-1 : ℤ) ^ x14.card *                                 have x15 : ℕ := (x14.biUnion fun (x15 : (Fin x3 × Fin (4 : ℕ)) × (Fin x3 × Fin (4 : ℕ)) × Fin x3 × Fin (4 : ℕ)) => {x15.1, x15.2.1, x15.2.2}).card;                                 if x15 ≤ x12 then (↑(((4 : ℕ) * x3 - x15).choose (x12 - x15)) : ℤ) else (0 : ℤ)) := by
  obtain ⟨d, hd, hB⟩ := hGeom
  refine ⟨d, hd, fun B => ?_⟩
  obtain ⟨p, hpB, hp, a, b, ha, c, hc, m, k, hm_lo, hm_hi, hk, hdom⟩ := hB B
  refine ⟨p, hpB, hp, a, b, ha, c, hc, ?_⟩
  dsimp only
  refine ⟨m, k, hm_lo, hk, ?_⟩
  let pt : Fin p × Fin 4 → ℕ × ℕ := fun q =>
    (q.1.val, (a * (q.1.val : ZMod p) ^ 2 + b * (q.1.val : ZMod p) + c q.2).val)
  let E : Finset ((Fin p × Fin 4) × (Fin p × Fin 4) × Fin p × Fin 4) :=
    Finset.univ.filter fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      (((pt t.2.1).1 : ℤ) - (pt t.1).1) * (((pt t.2.2).2 : ℤ) - (pt t.1).2) =
      (((pt t.2.1).2 : ℤ) - (pt t.1).2) * (((pt t.2.2).1 : ℤ) - (pt t.1).1)
  let cnt : Finset (Fin p × Fin 4) → ℕ := fun S =>
    (E.filter fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S).card
  have hEq := hBonf p m k E hm_hi
  have hSplit :
      (∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
        if cnt S = 0 then (1 : ℤ)
        else if cnt S ≤ 2 * k + 1 then (0 : ℤ)
        else -(((cnt S - 1).choose (2 * k + 1)) : ℤ)) =
      ((((Finset.univ : Finset (Fin p × Fin 4)).powersetCard m).filter fun S => cnt S = 0).card : ℤ) -
      ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m with 2 * k + 1 < cnt S,
        (((cnt S - 1).choose (2 * k + 1)) : ℤ) := by
    have hPoint : ∀ S : Finset (Fin p × Fin 4),
        (if cnt S = 0 then (1 : ℤ)
         else if cnt S ≤ 2 * k + 1 then (0 : ℤ)
         else -(((cnt S - 1).choose (2 * k + 1)) : ℤ)) =
        (if cnt S = 0 then (1 : ℤ) else (0 : ℤ)) -
        (if 2 * k + 1 < cnt S then (((cnt S - 1).choose (2 * k + 1)) : ℤ) else (0 : ℤ)) := by
      intro S
      by_cases h0 : cnt S = 0
      · simp [h0]
      · by_cases hle : cnt S ≤ 2 * k + 1
        · have hlt : ¬ (2 * k + 1 < cnt S) := by omega
          simp [h0, hle, hlt]
        · have hlt : 2 * k + 1 < cnt S := by omega
          simp [h0, hle, hlt]
    calc
      (∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
          if cnt S = 0 then (1 : ℤ)
          else if cnt S ≤ 2 * k + 1 then (0 : ℤ)
          else -(((cnt S - 1).choose (2 * k + 1)) : ℤ))
        = ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
            ((if cnt S = 0 then (1 : ℤ) else (0 : ℤ)) -
             (if 2 * k + 1 < cnt S then (((cnt S - 1).choose (2 * k + 1)) : ℤ) else (0 : ℤ))) := by
          refine Finset.sum_congr rfl fun S _ => hPoint S
      _ = (∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
            if cnt S = 0 then (1 : ℤ) else (0 : ℤ)) -
          (∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
            if 2 * k + 1 < cnt S then (((cnt S - 1).choose (2 * k + 1)) : ℤ) else (0 : ℤ)) := by
          rw [Finset.sum_sub_distrib]
      _ = ((((Finset.univ : Finset (Fin p × Fin 4)).powersetCard m).filter fun S => cnt S = 0).card : ℤ) -
          ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m with 2 * k + 1 < cnt S,
            (((cnt S - 1).choose (2 * k + 1)) : ℤ) := by
          rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (0 : ℤ) <
    ∑ x14 ∈ E.powerset with x14.card ≤ 2 * k + 1,
      (-1 : ℤ) ^ x14.card *
        (let x15 : ℕ := (x14.biUnion fun x15 => ({x15.1, x15.2.1, x15.2.2} : Finset (Fin p × Fin 4))).card;
         if x15 ≤ m then (((4 * p - x15).choose (m - x15)) : ℤ) else (0 : ℤ))
  rw [hEq]
  change (0 : ℤ) <
    ∑ S ∈ (Finset.univ : Finset (Fin p × Fin 4)).powersetCard m,
      if cnt S = 0 then (1 : ℤ)
      else if cnt S ≤ 2 * k + 1 then (0 : ℤ)
      else -(((cnt S - 1).choose (2 * k + 1)) : ℤ)
  rw [hSplit]
  exact hdom
