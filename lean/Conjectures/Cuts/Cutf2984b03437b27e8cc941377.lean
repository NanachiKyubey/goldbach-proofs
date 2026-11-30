import Mathlib

/-!
Split of OC-0105 by the lag of the reflected cell differences.  The double sum over
the two cell indices is separated into the short-lag half (t ≤ s) and the long-lag
half (s < t); the two halves are asked for one-sided losses of n/128 each, which
add up to the n/64 budget of the frozen statement.  This is a different axis from
the existing split that separates the one-point cell mass from the two-point
correlation: here both premises remain pure signed within-cell covariance bounds,
one per lag half.
-/

-- child 1 zh: 小滞后半边（t ≤ s）的反射块内差分贡献的单侧亏损不超过 n/128
-- child 1 en: One-sided loss at most n/128 from the short-lag half of the reflected within-cell differences
-- child 2 zh: 大滞后半边（s < t）的反射块内差分贡献的单侧亏损不超过 n/128
-- child 2 en: One-sided loss at most n/128 from the long-lag half of the reflected within-cell differences

theorem Conjectures.Cuts.Cutf2984b03437b27e8cc941377
    -- child 1 zh: 小滞后半边（t ≤ s）的单侧亏损界
    -- child 1 en: Short-lag half one-sided loss bound
    (h_short :
      let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K : ℕ, ∀ k ≥ K,
        let n : ℕ := 2^k;
        let H : ℕ := 2^(k-k/4);
        let B : ℕ := 2^(k/4-3);
        let p := fun j t : ℕ => n/2+j*H+t;
        let a := fun j t : ℕ => w (p j t);
        let b := fun j t : ℕ => w (n-p j t);
        -(n:ℝ)/128 ≤ (∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, if t ≤ s then (a j s-a j t)*(b j s-b j t) else 0) / (2*(H:ℝ))))
    -- child 2 zh: 大滞后半边（s < t）的单侧亏损界
    -- child 2 en: Long-lag half one-sided loss bound
    (h_long :
      let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K : ℕ, ∀ k ≥ K,
        let n : ℕ := 2^k;
        let H : ℕ := 2^(k-k/4);
        let B : ℕ := 2^(k/4-3);
        let p := fun j t : ℕ => n/2+j*H+t;
        let a := fun j t : ℕ => w (p j t);
        let b := fun j t : ℕ => w (n-p j t);
        -(n:ℝ)/128 ≤ (∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, if t ≤ s then 0 else (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ))))
    :
    (let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
     ∃ K : ℕ, ∀ k ≥ K,
      let n : ℕ := 2^k;
      let H : ℕ := 2^(k-k/4);
      let B : ℕ := 2^(k/4-3);
      let p := fun j t : ℕ => n/2+j*H+t;
      let a := fun j t : ℕ => w (p j t);
      let b := fun j t : ℕ => w (n-p j t);
      -(n : ℝ)/64 ≤
        ∑ j ∈ Finset.range B,
          (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
            (a j s-a j t) * (b j s-b j t)) / (2*(H : ℝ))) := by
  dsimp only
  let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  rcases h_short with ⟨K₁, h₁⟩
  rcases h_long with ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : K₂ ≤ k := le_trans (le_max_right _ _) hk
  set n : ℕ := 2^k with hn
  set H : ℕ := 2^(k-k/4) with hH
  set B : ℕ := 2^(k/4-3) with hB
  set p : ℕ → ℕ → ℕ := fun j t => n/2 + j*H + t with hp
  set a : ℕ → ℕ → ℝ := fun j t => w (p j t) with ha
  set b : ℕ → ℕ → ℝ := fun j t => w (n-p j t) with hb
  have hS : -(n : ℝ)/128 ≤
      ∑ j ∈ Finset.range B,
        (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
          if t ≤ s then (a j s-a j t)*(b j s-b j t) else 0) / (2*(H:ℝ)) := by
    simpa [w, hn, hH, hB, hp, ha, hb] using h₁ k hk₁
  have hL : -(n : ℝ)/128 ≤
      ∑ j ∈ Finset.range B,
        (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
          if t ≤ s then 0 else (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ)) := by
    simpa [w, hn, hH, hB, hp, ha, hb] using h₂ k hk₂
  have key : ∀ j : ℕ,
      (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s - a j t) * (b j s - b j t))
        = (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
              if t ≤ s then (a j s - a j t) * (b j s - b j t) else 0)
          + (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
              if t ≤ s then 0 else (a j s - a j t) * (b j s - b j t)) := by
    intro j
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hts : t ≤ s
    · simp [hts]
    · simp [hts]
  have hsplit :
      (∑ j ∈ Finset.range B,
          (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
            (a j s - a j t) * (b j s - b j t)) / (2*(H:ℝ)))
        = (∑ j ∈ Finset.range B,
              (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
                if t ≤ s then (a j s - a j t) * (b j s - b j t) else 0) / (2*(H:ℝ)))
          + (∑ j ∈ Finset.range B,
              (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H,
                if t ≤ s then 0 else (a j s - a j t) * (b j s - b j t)) / (2*(H:ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [key j, add_div]
  rw [hsplit]
  linarith