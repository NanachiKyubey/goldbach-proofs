import Mathlib

-- child 1 zh: 对按横坐标排序的三点，用无分割、只跨过最后一点、跨过最后两点的三种水平绕回情形，界定产生整数共线的循环平移次数。
-- child 1 en: For three points in increasing or equal horizontal coordinate, bound the number of collinear horizontal cyclic lifts by the three wrap lengths selected by their signed determinants.
-- child 2 zh: 每个有限方格点集都有一个保留点数的水平循环平移，使其字典序共线三元组数乘边长不超过原有序三元组的共线平移次数总和。
-- child 2 en: Some horizontal cyclic translate preserves cardinality and has at most the mean collinear triple count obtained by summing lift frequencies over the original ordered triples.
-- child 3 zh: 沿无界边长寻找点集，使三种绕回区段的加权总长度小于点数扣去目标密度后的预算乘边长，且目标密度比 3/2 高一个固定正数。
-- child 3 en: Along unbounded side lengths, construct sets whose total three-region wrap weight fits the side length times the excess of their size above a fixed density greater than three halves.

theorem Conjectures.Cuts.Cut197c78f59a08f6f3f11a846d
    (liftBound : by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let sh (n k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (Nat.mod (a.1+k) n, a.2)
      let freq (n : ℕ) (a b c : ℕ × ℕ) := ((Finset.range n).filter
        (fun k => det (sh n k a) (sh n k b) (sh n k c) = 0)).card
      let w (n : ℕ) (a b c : ℕ × ℕ) :=
        (if det a b c = 0 then n - (c.1-a.1) else 0) +
        (if det a b c = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1-b.1 else 0) +
        (if det a b c = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1-a.1 else 0)
      exact ∀ (n : ℕ) (a b c : ℕ × ℕ), a.1 ≤ b.1 → b.1 ≤ c.1 → c.1 < n →
        freq n a b c ≤ w n a b c)
    (averaging : by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let sh (n k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (Nat.mod (a.1+k) n, a.2)
      let freq (n : ℕ) (a b c : ℕ × ℕ) := ((Finset.range n).filter
        (fun k => det (sh n k a) (sh n k b) (sh n k c) = 0)).card
      let ltP (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
      let ord (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter
        (fun t => ltP t.1.1 t.1.2 ∧ ltP t.1.2 t.2)
      let col (S : Finset (ℕ × ℕ)) := ((ord S).filter
        (fun t => det t.1.1 t.1.2 t.2 = 0)).card
      exact ∀ n : ℕ, 0 < n → ∀ S : Finset (ℕ × ℕ), (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
        ∃ k ∈ Finset.range n, let T := S.image (sh n k)
        (∀ a ∈ T, a.1 < n ∧ a.2 < n) ∧ T.card = S.card ∧
          n * col T ≤ ∑ t ∈ ord S, freq n t.1.1 t.1.2 t.2)
    (construction : by
      classical
      let det (a b c : ℕ × ℕ) : ℤ :=
        ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
      let w (n : ℕ) (a b c : ℕ × ℕ) :=
        (if det a b c = 0 then n - (c.1-a.1) else 0) +
        (if det a b c = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1-b.1 else 0) +
        (if det a b c = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1-a.1 else 0)
      let ltP (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
      let ord (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter
        (fun t => ltP t.1.1 t.1.2 ∧ ltP t.1.2 t.2)
      exact ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
        (∀ a ∈ S, a.1 < n ∧ a.2 < n) ∧
        ((3/2 : ℝ) + d) * (n : ℝ) * n + ((∑ t ∈ ord S, w n t.1.1 t.1.2 t.2 : ℕ) : ℝ)
          ≤ (S.card : ℝ) * n) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  classical
  let det (a b c : ℕ × ℕ) : ℤ :=
    ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) - ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1)
  let sh (n k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := (Nat.mod (a.1+k) n, a.2)
  let freq (n : ℕ) (a b c : ℕ × ℕ) := ((Finset.range n).filter
    (fun k => det (sh n k a) (sh n k b) (sh n k c) = 0)).card
  let w (n : ℕ) (a b c : ℕ × ℕ) :=
    (if det a b c = 0 then n - (c.1-a.1) else 0) +
    (if det a b c = -(n : ℤ) * ((b.2 : ℤ) - a.2) then c.1-b.1 else 0) +
    (if det a b c = (n : ℤ) * ((c.2 : ℤ) - b.2) then b.1-a.1 else 0)
  let ltP (a b : ℕ × ℕ) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
  let ord (S : Finset (ℕ × ℕ)) := ((S ×ˢ S) ×ˢ S).filter
    (fun t => ltP t.1.1 t.1.2 ∧ ltP t.1.2 t.2)
  let col (S : Finset (ℕ × ℕ)) := ((ord S).filter
    (fun t => det t.1.1 t.1.2 t.2 = 0)).card
  obtain ⟨d, hd, h⟩ := construction
  refine ⟨d, hd, ?_⟩
  intro B
  obtain ⟨n, hn, S, hS, hbudget⟩ := h B
  have hnpos : 0 < n := by omega
  obtain ⟨k, _, hbounds, hcard, hmean⟩ := averaging n hnpos S hS
  let T := S.image (sh n k)
  refine ⟨n, hn, T, hbounds, ?_⟩
  have hsum : (∑ t ∈ ord S, freq n t.1.1 t.1.2 t.2) ≤
      ∑ t ∈ ord S, w n t.1.1 t.1.2 t.2 := by
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨hm, hab, hbc⟩ := Finset.mem_filter.mp ht
    have hc := (hS t.2 (Finset.mem_product.mp hm).2).1
    exact liftBound n _ _ _ (hab.elim Nat.le_of_lt (fun z => z.1.le))
      (hbc.elim Nat.le_of_lt (fun z => z.1.le)) hc
  have hnat : n * col T ≤ ∑ t ∈ ord S, w n t.1.1 t.1.2 t.2 := hmean.trans hsum
  have hr : (n : ℝ) * (col T : ℝ) ≤ ((∑ t ∈ ord S, w n t.1.1 t.1.2 t.2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have ht : ((3/2 : ℝ) + d) * n + (col T : ℝ) ≤ (T.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hnpos : (0:ℝ) < n)
    rw [hcard]
    linarith
  convert ht using 2
  apply congrArg (fun m : ℕ => (m : ℝ))
  apply congrArg Finset.card
  ext t
  simp only [ord, det, ltP, Finset.mem_filter, sub_eq_zero]
  tauto
