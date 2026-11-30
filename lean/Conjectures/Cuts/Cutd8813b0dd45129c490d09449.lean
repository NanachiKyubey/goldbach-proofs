import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- child 1 zh: 两个内部不相交的旋转单位正方形存在一条有向边法线，使两中心的投影差至少等于两个投影半宽之和。
-- child 1 en: Two interior-disjoint rotated unit squares have a signed edge normal separating their projections, with boundary contact allowed.
-- child 2 zh: 对每组十七个朝向及每对方块选定的有向边法线，构造非负权重，使中心系数相消、外框边长系数归一，并给出 4.67553 的下界。
-- child 2 en: For each orientation and signed normal assignment, find nonnegative wall and pair weights balancing each centre coordinate and certifying side at least 4.67553.

theorem Conjectures.Cuts.Cutd8813b0dd45129c490d09449
    (hSep :
      let normal := fun (a b c d p q : ℝ) =>
        (p, q) = (a, b) ∨ (p, q) = (-a, -b) ∨ (p, q) = (-b, a) ∨ (p, q) = (b, -a) ∨
      (p, q) = (c, d) ∨ (p, q) = (-c, -d) ∨ (p, q) = (-d, c) ∨ (p, q) = (d, -c)
      let width := fun (a b p q : ℝ) => |a*p + b*q| + |(-b)*p + a*q|
      ∀ a b c d u v : ℝ, a^2 + b^2 = 1 → c^2 + d^2 = 1 →
        (∀ X Y : ℝ, |a*X + b*Y| < 1/2 ∧ |(-b)*X + a*Y| < 1/2 →
          ¬ (|c*(X-u) + d*(Y-v)| < 1/2 ∧ |(-d)*(X-u) + c*(Y-v)| < 1/2)) →
        ∃ p q : ℝ, normal a b c d p q ∧
          width a b p q + width c d p q ≤ 2*(p*u + q*v))
    (hDual :
      let normal := fun (a b c d p q : ℝ) =>
        (p, q) = (a, b) ∨ (p, q) = (-a, -b) ∨ (p, q) = (-b, a) ∨ (p, q) = (b, -a) ∨
      (p, q) = (c, d) ∨ (p, q) = (-c, -d) ∨ (p, q) = (-d, c) ∨ (p, q) = (d, -c)
      let width := fun (a b p q : ℝ) => |a*p + b*q| + |(-b)*p + a*q|
      ∀ (a b : Fin 17 → ℝ) (p q : Fin 17 → Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1) →
        (∀ i j, i ≠ j → normal (a i) (b i) (a j) (b j) (p i j) (q i j)) →
        (∀ i, p i i = 0 ∧ q i i = 0) →
        ∃ (l r d u : Fin 17 → ℝ) (e : Fin 17 → Fin 17 → ℝ),
          (∀ i, 0 ≤ l i ∧ 0 ≤ r i ∧ 0 ≤ d i ∧ 0 ≤ u i) ∧
          (∀ i j, 0 ≤ e i j) ∧
          (∀ i, l i - r i = (∑ j, e i j * p i j) - ∑ j, e j i * p j i) ∧
          (∀ i, d i - u i = (∑ j, e i j * q i j) - ∑ j, e j i * q j i) ∧
          (∑ i, (r i + u i)) = 1 ∧
          2*(467553/100000 : ℝ) ≤
            (∑ i, (l i + r i + d i + u i) * (|a i| + |b i|)) +
            ∑ i, ∑ j, e i j * (width (a i) (b i) (p i j) (q i j) +
                                width (a j) (b j) (p i j) (q i j))) : (∀ (x1 : ℝ), (∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) := by
  classical
  have edgeBalance (f : Fin 17 → Fin 17 → ℝ) (z : Fin 17 → ℝ) :
      (∑ i, ∑ j, f i j * (z j - z i)) =
        ∑ i, ((∑ j, f j i) - ∑ j, f i j) * z i := by
    have swap : (∑ i, ∑ j, f i j * z j) = ∑ i, ∑ j, f j i * z i := Finset.sum_comm
    simp only [mul_sub, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, swap]
  intro s pack
  obtain ⟨x, y, a, b, wall, apart⟩ := pack
  let normal := fun (a b c d p q : ℝ) =>
    (p, q) = (a, b) ∨ (p, q) = (-a, -b) ∨ (p, q) = (-b, a) ∨ (p, q) = (b, -a) ∨
      (p, q) = (c, d) ∨ (p, q) = (-c, -d) ∨ (p, q) = (-d, c) ∨ (p, q) = (d, -c)
  let width := fun (a b p q : ℝ) => |a*p + b*q| + |(-b)*p + a*q|
  have axes (i j : Fin 17) : ∃ p q : ℝ,
      (i ≠ j → normal (a i) (b i) (a j) (b j) p q) ∧
      (i = j → p = 0 ∧ q = 0) ∧
      width (a i) (b i) p q + width (a j) (b j) p q ≤
        2*(p*(x j - x i) + q*(y j - y i)) := by
    by_cases hij : i = j
    · subst j
      exact ⟨0, 0, fun h => (h rfl).elim, fun _ => ⟨rfl, rfl⟩, by simp [width]⟩
    · obtain ⟨p, q, hn, hg⟩ := hSep (a i) (b i) (a j) (b j) (x j-x i) (y j-y i)
          (wall i).1 (wall j).1 (by
            intro X Y hxy
            have ht := apart i j hij (X+x i) (Y+y i)
            convert ht (by simpa only [add_sub_cancel_right] using hxy) using 1
            ring_nf)
      exact ⟨p, q, fun _ => hn, fun h => (hij h).elim, hg⟩
  choose p q hn diag sep using axes
  obtain ⟨l, r, d, u, e, hw, he, hx, hy, mass, budget⟩ :=
    hDual a b p q (fun i => (wall i).1) hn (fun i => diag i i rfl)
  let wx := fun i : Fin 17 => (l i - r i) * x i
  let wy := fun i : Fin 17 => (d i - u i) * y i
  have walls (i : Fin 17) :
      (l i + r i + d i + u i) * (|a i| + |b i|) ≤
        2*(s*(r i+u i) + wx i + wy i) := by
    obtain ⟨_, hl, hr, hd, hu⟩ := wall i
    obtain ⟨hl0, hr0, hd0, hu0⟩ := hw i
    dsimp only [wx, wy]
    linarith only [mul_le_mul_of_nonneg_left hl hl0, mul_le_mul_of_nonneg_left hr hr0,
      mul_le_mul_of_nonneg_left hd hd0, mul_le_mul_of_nonneg_left hu hu0]
  have pairs (i j : Fin 17) :
      e i j * (width (a i) (b i) (p i j) (q i j) + width (a j) (b j) (p i j) (q i j)) ≤
        2*((e i j*p i j)*(x j-x i) + (e i j*q i j)*(y j-y i)) := by
    linarith only [mul_le_mul_of_nonneg_left (sep i j) (he i j)]
  have cancelX : (∑ i, ∑ j, (e i j*p i j)*(x j-x i)) = -(∑ i, wx i) := by
    rw [edgeBalance (fun i j => e i j*p i j) x, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [wx]
    rw [hx i]
    ring
  have cancelY : (∑ i, ∑ j, (e i j*q i j)*(y j-y i)) = -(∑ i, wy i) := by
    rw [edgeBalance (fun i j => e i j*q i j) y, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [wy]
    rw [hy i]
    ring
  have wallSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => walls i)
  have pairSum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => pairs i j))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, mass, mul_one] at wallSum
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, cancelX, cancelY] at pairSum
  change 2*(467553/100000 : ℝ) ≤
    (∑ i, (l i + r i + d i + u i) * (|a i| + |b i|)) +
      ∑ i, ∑ j, e i j * (width (a i) (b i) (p i j) (q i j) +
                         width (a j) (b j) (p i j) (q i j)) at budget
  linarith only [budget, wallSum, pairSum]
