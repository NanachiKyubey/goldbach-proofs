import Mathlib

/-!
Cut lemma: pass from the closed prime sum `∑_{p ≤ t} 1/p` to the half-open one
`∑_{p < x} 1/p` using left-continuity of `f` at the integer points.

Strategy.  Let `x ∈ (a, b]` and `n = ⌈x⌉₊`.
* If `x` is not an integer, then `⌈x⌉₊ = ⌊x⌋₊ + 1`, so `∑_{p < ⌈x⌉₊} 1/p = ∑_{p ≤ ⌊x⌋₊} 1/p`
  and the hypothesis at `t = x` gives the conclusion directly.
* If `x = n` is an integer, then `∑_{p < n} 1/p = ∑_{p ≤ n-1} 1/p`, and for every `t` just
  below `n` we have `⌊t⌋₊ = n - 1`, so `f t ≤ ∑_{p ≤ n-1} 1/p`; continuity of `f` at `n`
  (available because `n ∈ (a, b]`) lets `t → n⁻` and gives `f n ≤ ∑_{p ≤ n-1} 1/p`.
-/

namespace Conjectures.Cuts.Taskcc83cd315f52c914be5611ee_aux

private lemma filter_range_succ (n : ℕ) :
    (Finset.range (n + 1)).filter Nat.Prime = (Finset.Ioc 0 n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩

private lemma filter_range_pred (n : ℕ) :
    (Finset.range n).filter Nat.Prime = (Finset.Ioc 0 (n - 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩

end Conjectures.Cuts.Taskcc83cd315f52c914be5611ee_aux

open Conjectures.Cuts.Taskcc83cd315f52c914be5611ee_aux

theorem Conjectures.Cuts.Taskcc83cd315f52c914be5611ee :
    ∀ (x1 : ℝ → ℝ) (x2 x3 : ℝ), (0 : ℝ) < x2 →
      (∀ x5 ∈ Set.Ioc x2 x3, ContinuousAt x1 x5) →
      (∀ x6 ∈ Set.Icc x2 x3,
        x1 x6 ≤ ∑ x8 ∈ Finset.Ioc (0 : ℕ) ⌊x6⌋₊ with Nat.Prime x8, (1 : ℝ) / ↑x8) →
      ∀ x7 ∈ Set.Ioc x2 x3,
        x1 x7 ≤ ∑ x9 ∈ Finset.range ⌈x7⌉₊ with Nat.Prime x9, (1 : ℝ) / ↑x9 := by
  intro x1 x2 x3 hx2 hcont hbound x7 hx7
  have hx7pos : (0 : ℝ) < x7 := lt_trans hx2 hx7.1
  have hx7mem : x7 ∈ Set.Icc x2 x3 := ⟨hx7.1.le, hx7.2⟩
  by_cases hfloor : (⌊x7⌋₊ : ℝ) = x7
  · -- integer case: use continuity from the left
    set n := ⌊x7⌋₊ with hn
    have hx7n : x7 = (n : ℝ) := hfloor.symm
    have hceil : ⌈x7⌉₊ = n := by rw [hx7n, Nat.ceil_natCast]
    have hn1 : 1 ≤ n := by
      by_contra h
      have hn0 : n = 0 := by omega
      rw [hx7n, hn0] at hx7pos
      norm_num at hx7pos
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hceil, filter_range_pred n]
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.mp (hcont x7 hx7) ε hε
    set d := min (δ / 2) (min ((x7 - x2) / 2) (1 / 2)) with hd
    have hd0 : 0 < d := by
      rw [hd]
      exact lt_min (half_pos hδ) (lt_min (by linarith [hx7.1]) (by norm_num))
    have hdδ : d < δ := by
      rw [hd]
      have := min_le_left (δ / 2) (min ((x7 - x2) / 2) (1 / 2))
      linarith
    have hdx : d ≤ (x7 - x2) / 2 := by
      rw [hd]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hd1 : d ≤ 1 / 2 := by
      rw [hd]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    set t := x7 - d with ht
    have htx : x2 < t := by
      rw [ht]; linarith
    have htl : t < x7 := by rw [ht]; linarith
    have htmem : t ∈ Set.Icc x2 x3 := ⟨htx.le, le_trans htl.le hx7.2⟩
    have hfloor_t : ⌊t⌋₊ = n - 1 := by
      rw [Nat.floor_eq_iff (le_trans hx2.le htx.le)]
      rw [ht, hx7n, hcast]
      constructor
      · linarith
      · linarith
    have hfb := hbound t htmem
    rw [hfloor_t] at hfb
    have hdist : dist t x7 < δ := by
      rw [Real.dist_eq, ht]
      have : t - x7 = -d := by rw [ht]; ring
      rw [this, abs_neg, abs_of_pos hd0]
      exact hdδ
    have hε' := hδε hdist
    rw [Real.dist_eq] at hε'
    have habs := (abs_lt.mp hε').1
    linarith
  · -- non-integer case: the hypothesis at `t = x` is exactly the goal
    have hceil : ⌈x7⌉₊ = ⌊x7⌋₊ + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      constructor
      · have hlt : (⌊x7⌋₊ : ℝ) < x7 := lt_of_le_of_ne (Nat.floor_le hx7pos.le) hfloor
        have hsub : ⌊x7⌋₊ + 1 - 1 = ⌊x7⌋₊ := by omega
        simpa [hsub] using hlt
      · have hlt : x7 < (⌊x7⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x7
        push_cast
        exact hlt.le
    rw [hceil, filter_range_succ]
    exact hbound x7 hx7mem
