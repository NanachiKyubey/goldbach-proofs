import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


-- child 1 zh: 任意两个内部不交的单位正方形都有来自某一方边方向的有向分离轴，投影中心差严格为正并至少覆盖两方支撑宽度之和的一半。
-- child 1 en: Two interior-disjoint unit squares have an oriented separating side axis, with positive center projection and the required support gap.
-- child 2 zh: 任意十七个单位方向及具有正势的逐对边方向，都有非负平衡对偶权重，其负壁权总量为一且目标值严格超过两倍精确常数。
-- child 2 en: Every positive-potential side-axis assignment on seventeen unit frames has balanced nonnegative dual weights with unit negative-wall mass and objective strictly above twice the exact constant.

set_option maxRecDepth 2048 in
theorem Conjectures.Cuts.Cut036a11bdd56f463579690df7
    (hAxes :
      let normal := fun (a b c d u v : ℝ) =>
        (u, v) = (a, b) ∨ (u, v) = (-a, -b) ∨
        (u, v) = (-b, a) ∨ (u, v) = (b, -a) ∨
        (u, v) = (c, d) ∨ (u, v) = (-c, -d) ∨
        (u, v) = (-d, c) ∨ (u, v) = (d, -c)
      let support := fun (a b u v : ℝ) => |a * u + b * v| + |-b * u + a * v|
      ∀ x y a b X Y c d : ℝ,
        a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 →
        (∀ P Q : ℝ,
          (|a * (P - x) + b * (Q - y)| < 1 / 2 ∧
            |-b * (P - x) + a * (Q - y)| < 1 / 2) →
          ¬ (|c * (P - X) + d * (Q - Y)| < 1 / 2 ∧
            |-d * (P - X) + c * (Q - Y)| < 1 / 2)) →
        ∃ u v : ℝ, normal a b c d u v ∧
          0 < u * (X - x) + v * (Y - y) ∧
          support a b u v + support c d u v ≤ 2 * (u * (X - x) + v * (Y - y)))
    (hCertificates :
      let I := Fin 17
      let E := {ij : I × I // ij.1 < ij.2}
      let normal := fun (a b c d u v : ℝ) =>
        (u, v) = (a, b) ∨ (u, v) = (-a, -b) ∨
        (u, v) = (-b, a) ∨ (u, v) = (b, -a) ∨
        (u, v) = (c, d) ∨ (u, v) = (-c, -d) ∨
        (u, v) = (-d, c) ∨ (u, v) = (d, -c)
      let support := fun (a b u v : ℝ) => |a * u + b * v| + |-b * u + a * v|
      ∀ (a b : I → ℝ) (u v : E → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1) →
        (∀ e, normal (a e.1.1) (b e.1.1) (a e.1.2) (b e.1.2) (u e) (v e)) →
        (∃ x y : I → ℝ, ∀ e, 0 < u e * (x e.1.2 - x e.1.1) +
          v e * (y e.1.2 - y e.1.1)) →
        ∃ (A B C D : I → ℝ) (weight : E → ℝ),
          (∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ C i ∧ 0 ≤ D i) ∧
          (∀ e, 0 ≤ weight e) ∧
          (∀ i, A i - B i =
            (∑ e, if e.1.1 = i then weight e * u e else 0) -
            ∑ e, if e.1.2 = i then weight e * u e else 0) ∧
          (∀ i, C i - D i =
            (∑ e, if e.1.1 = i then weight e * v e else 0) -
            ∑ e, if e.1.2 = i then weight e * v e else 0) ∧
          (∑ i, (B i + D i)) = 1 ∧
          2 * (467553 / 100000 : ℝ) <
            (∑ i, (A i + B i + C i + D i) * (|a i| + |b i|)) +
            ∑ e, weight e * (support (a e.1.1) (b e.1.1) (u e) (v e) +
              support (a e.1.2) (b e.1.2) (u e) (v e))) :
    (¬((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧ ∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) := by
  classical
  
  
  have incidence_sum {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      (tail head : E → I) (q : E → ℝ) (p : I → ℝ) :
      (∑ i, ((∑ e, if tail e = i then q e else 0) -
        ∑ e, if head e = i then q e else 0) * p i) =
      ∑ e, q e * (p (tail e) - p (head e)) := by
    classical
    have ht (f : E → I) :
        (∑ i, (∑ e, if f e = i then q e else 0) * p i) =
        ∑ e, q e * p (f e) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp [ite_mul]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [ht tail, ht head]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  
  have weak_dual_bound {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
      (tail head : E → I) (s : ℝ) (x y width A B C D : I → ℝ)
      (u v cost weight : E → ℝ)
      (hbox : ∀ i, width i ≤ 2 * x i ∧ width i ≤ 2 * (s - x i) ∧
        width i ≤ 2 * y i ∧ width i ≤ 2 * (s - y i))
      (hsep : ∀ e, cost e ≤ 2 * (u e * (x (head e) - x (tail e)) +
        v e * (y (head e) - y (tail e))))
      (hwall : ∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ C i ∧ 0 ≤ D i)
      (hweight : ∀ e, 0 ≤ weight e)
      (hx : ∀ i, A i - B i =
        (∑ e, if tail e = i then weight e * u e else 0) -
        ∑ e, if head e = i then weight e * u e else 0)
      (hy : ∀ i, C i - D i =
        (∑ e, if tail e = i then weight e * v e else 0) -
        ∑ e, if head e = i then weight e * v e else 0)
      (hnorm : ∑ i, (B i + D i) = 1) :
      (∑ i, (A i + B i + C i + D i) * width i) +
        (∑ e, weight e * cost e) ≤ 2 * s := by
    classical
    have hw : (∑ i, (A i + B i + C i + D i) * width i) ≤
        ∑ i, (2 * A i * x i + 2 * B i * (s - x i) +
          2 * C i * y i + 2 * D i * (s - y i)) := by
      apply Finset.sum_le_sum
      intro i _
      have hA := mul_le_mul_of_nonneg_left (hbox i).1 (hwall i).1
      have hB := mul_le_mul_of_nonneg_left (hbox i).2.1 (hwall i).2.1
      have hC := mul_le_mul_of_nonneg_left (hbox i).2.2.1 (hwall i).2.2.1
      have hD := mul_le_mul_of_nonneg_left (hbox i).2.2.2 (hwall i).2.2.2
      nlinarith
    have he : (∑ e, weight e * cost e) ≤
        ∑ e, 2 * weight e * (u e * (x (head e) - x (tail e)) +
          v e * (y (head e) - y (tail e))) := by
      apply Finset.sum_le_sum
      intro e _
      have h := mul_le_mul_of_nonneg_left (hsep e) (hweight e)
      nlinarith
    have hxsum : (∑ i, (A i - B i) * x i) =
        ∑ e, weight e * u e * (x (tail e) - x (head e)) := by
      simp_rw [hx]
      exact incidence_sum tail head (fun e => weight e * u e) x
    have hysum : (∑ i, (C i - D i) * y i) =
        ∑ e, weight e * v e * (y (tail e) - y (head e)) := by
      simp_rw [hy]
      exact incidence_sum tail head (fun e => weight e * v e) y
    have hwid : (∑ i, (2 * A i * x i + 2 * B i * (s - x i) +
        2 * C i * y i + 2 * D i * (s - y i))) =
        2 * s * (∑ i, (B i + D i)) + 2 * (∑ i, (A i - B i) * x i) +
          2 * (∑ i, (C i - D i) * y i) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have heid : (∑ e, 2 * weight e * (u e * (x (head e) - x (tail e)) +
        v e * (y (head e) - y (tail e)))) =
        -2 * (∑ e, weight e * u e * (x (tail e) - x (head e))) -
          2 * (∑ e, weight e * v e * (y (tail e) - y (head e))) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    have total := add_le_add hw he
    rw [hwid, heid, ← hxsum, ← hysum, hnorm] at total
    linarith
  
  dsimp only at hAxes hCertificates
  rintro ⟨_, x, y, a, b, hbox, hdisjoint⟩
  let E := {ij : Fin 17 × Fin 17 // ij.1 < ij.2}
  have hpair : ∀ e : E, ∃ u v : ℝ,
      ((u, v) = (a e.1.1, b e.1.1) ∨ (u, v) = (-a e.1.1, -b e.1.1) ∨
        (u, v) = (-b e.1.1, a e.1.1) ∨ (u, v) = (b e.1.1, -a e.1.1) ∨
        (u, v) = (a e.1.2, b e.1.2) ∨ (u, v) = (-a e.1.2, -b e.1.2) ∨
        (u, v) = (-b e.1.2, a e.1.2) ∨ (u, v) = (b e.1.2, -a e.1.2)) ∧
      0 < u * (x e.1.2 - x e.1.1) + v * (y e.1.2 - y e.1.1) ∧
      (|a e.1.1 * u + b e.1.1 * v| + |-b e.1.1 * u + a e.1.1 * v|) +
        (|a e.1.2 * u + b e.1.2 * v| + |-b e.1.2 * u + a e.1.2 * v|) ≤
        2 * (u * (x e.1.2 - x e.1.1) + v * (y e.1.2 - y e.1.1)) := by
    intro e
    exact hAxes (x e.1.1) (y e.1.1) (a e.1.1) (b e.1.1)
      (x e.1.2) (y e.1.2) (a e.1.2) (b e.1.2)
      (hbox e.1.1).1 (hbox e.1.2).1
      (hdisjoint e.1.1 e.1.2 (ne_of_lt e.2))
  choose u v hnormal hpositive hgap using hpair
  obtain ⟨A, B, C, D, weight, hwall, hweight, hx, hy, hnorm, hvalue⟩ :=
    hCertificates a b u v (fun i => (hbox i).1) hnormal ⟨x, y, hpositive⟩
  have hbound := weak_dual_bound
    (fun e : E => e.1.1) (fun e : E => e.1.2) (467553 / 100000)
    x y (fun i => |a i| + |b i|) A B C D u v
    (fun e => (|a e.1.1 * u e + b e.1.1 * v e| +
      |-b e.1.1 * u e + a e.1.1 * v e|) +
      (|a e.1.2 * u e + b e.1.2 * v e| +
      |-b e.1.2 * u e + a e.1.2 * v e|))
    weight (fun i => (hbox i).2) hgap hwall hweight hx hy hnorm
  exact (not_lt_of_ge hbound) hvalue
