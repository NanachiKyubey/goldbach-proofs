import Goldbach.DoubleSieve6Chambers

/-! Project an alternating chain to the residual recurrences in each slot. -/

namespace Goldbach.DS6.Finite

open Finset DS5Score
open scoped Classical

noncomputable section

private theorem fold_left_slot {α β L R : Type} (left : L → α → ℝ) (right : R → β → ℝ)
    (pairs : List (R × L)) (s : ResidualState α β) (x : α) :
    (pairs.foldl (fun s p => (s.subtractRight (right p.1)).subtractLeft (left p.2)) s).left x =
      (pairs.map Prod.snd).foldl (fun r D => max 0 (r - left D x)) (s.left x) := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    rfl

private theorem fold_right_slot {α β L R : Type} (left : L → α → ℝ) (right : R → β → ℝ)
    (pairs : List (R × L)) (s : ResidualState α β) (x : β) :
    (pairs.foldl (fun s p => (s.subtractRight (right p.1)).subtractLeft (left p.2)) s).right x =
      (pairs.map Prod.fst).foldl (fun r D => max 0 (r - right D x)) (s.right x) := by
  induction pairs generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    rfl

theorem chain_left_slot {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (left : L → α → ℝ) (right : R → β → ℝ) (x : α) :
    (c.eval p q left right).left x = (c.pairs.map Prod.snd).foldl
      (fun r D => max 0 (r - left D x)) (max 0 (left c.first x - indicator p x)) := by
  have he := fold_left_slot left right c.pairs (ResidualState.start p q (left c.first)) x
  have hproj (s : ResidualState α β) (D : β → ℝ) : (s.subtractRight D).left = s.left := rfl
  cases h : c.lastRight <;> simpa only [Chain.eval, h, hproj, ResidualState.start] using he

theorem chain_right_slot {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (left : L → α → ℝ) (right : R → β → ℝ) (x : β) :
    (c.eval p q left right).right x = ((c.pairs.map Prod.fst) ++ c.lastRight.toList).foldl
      (fun r D => max 0 (r - right D x)) (indicator q x) := by
  have he := fold_right_slot left right c.pairs (ResidualState.start p q (left c.first)) x
  cases h : c.lastRight with
  | none => simpa only [Chain.eval, h, Option.toList_none, List.append_nil, ResidualState.start] using he
  | some D =>
    simp only [Chain.eval, h, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change max 0 (_ - right D x) = max 0 (_ - right D x)
    rw [he]
    rfl

/-- All table-dependent left residuals agree at two points whose table values
and prime indicators agree. -/
theorem chain_left_congr {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (left : L → α → ℝ) (right : R → β → ℝ) {x y : α}
    (h : ∀ D, left D x = left D y) (hp : indicator p x = indicator p y) :
    (c.eval p q left right).left x = (c.eval p q left right).left y := by
  rw [chain_left_slot, chain_left_slot, h, hp]
  congr 1
  funext r D
  rw [h]

/-- All table-dependent right residuals agree at two points whose table
values and prime indicators agree. -/
theorem chain_right_congr {α β L R : Type} (c : Chain L R) (p : α) (q : β)
    (left : L → α → ℝ) (right : R → β → ℝ) {x y : β}
    (h : ∀ D, right D x = right D y) (hp : indicator q x = indicator q y) :
    (c.eval p q left right).right x = (c.eval p q left right).right y := by
  rw [chain_right_slot, chain_right_slot, hp]
  congr 1
  funext r D
  rw [h]

/-- Below the eighth degree, the prime and composite mesh are exhaustive. -/
theorem openType_degree {g : Grid} {t : ℚ} (hg : g.Valid t) (ht : (1 / 8 : ℚ) < t)
    {k : ℕ} {u : Fin k → ℝ} (hu : g.openType (.composite k u)) : 2 ≤ k ∧ k ≤ 7 := by
  have hsum := hu.2.2.1
  have htR : (1 / 8 : ℝ) < (t : ℝ) := by
    have h : ((1 / 8 : ℚ) : ℝ) < (t : ℝ) := Rat.cast_lt.mpr ht
    simpa using h
  have h : (k : ℝ) * (t : ℝ) ≤ 1 := by
    calc
      _ = ∑ _ : Fin k, (t : ℝ) := by simp
      _ ≤ ∑ i, u i := sum_le_sum fun i _ => by simpa only [hg.exponent_eq] using hu.2.2.2.1 i
      _ = 1 := hsum
  refine ⟨hu.1, ?_⟩
  by_contra! he
  have h8 : (8 : ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
  nlinarith only [h, h8, htR, mul_nonneg (sub_nonneg.mpr h8) (show 0 ≤ (t : ℝ) by linarith)]

/-- The peak can be checked at one representative of each achievable score
vector and at the prime. The given representative map may be different in
both slots. -/
theorem terminal_of_representatives {w : Witness} {L R : Type}
    (l : L → RoughType) (r : R → RoughType)
    (hl : ∀ x, w.leftGrid.openType x → ∃ i,
      indicator RoughType.prime x = indicator .prime (l i) ∧
      ∀ D : Table, D.score w.leftGrid x = D.score w.leftGrid (l i))
    (hr : ∀ x, w.rightGrid.openType x → ∃ i,
      indicator RoughType.prime x = indicator .prime (r i) ∧
      ∀ D : Table, D.score w.rightGrid x = D.score w.rightGrid (r i))
    (hPeak : match w.terminalSlot with
      | .left => ∀ i, w.state.left (l i) ≤ w.peak
      | .right => ∀ i, w.state.right (r i) ≤ w.peak) :
    w.state.terminalBound w.terminalSlot w.peak w.leftGrid.openType w.rightGrid.openType := by
  cases hs : w.terminalSlot with
  | left =>
    rw [hs] at hPeak
    intro x hx
    obtain ⟨i, hp, h⟩ := hl x hx
    exact (chain_left_congr w.tables .prime .prime (Table.score w.leftGrid) (Table.score w.rightGrid) h hp).le.trans (hPeak i)
  | right =>
    rw [hs] at hPeak
    intro x hx
    obtain ⟨i, hp, h⟩ := hr x hx
    exact (chain_right_congr w.tables .prime .prime (Table.score w.leftGrid) (Table.score w.rightGrid) h hp).le.trans (hPeak i)

end
end Goldbach.DS6.Finite
