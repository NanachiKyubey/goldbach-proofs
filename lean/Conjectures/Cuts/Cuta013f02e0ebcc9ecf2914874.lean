import Mathlib

-- child 1 zh: 反射块内差分双和与块内协方差（对角素数对主和减去块均值乘积）的精确代数恒等式。
-- child 1 en: Exact covariance identity equating the reflected within-cell double-difference sum to the diagonal prime-pair sum minus the product of cell sums divided by H.
-- child 2 zh: 反射块内协方差（对角素数对主和减去块均值乘积）的逐尺度单侧下界 −n/64。
-- child 2 en: Scale-by-scale one-sided lower bound -n/64 for the reflected within-cell covariance sum.

theorem Conjectures.Cuts.Cuta013f02e0ebcc9ecf2914874
    (h₁ : let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∀ k : ℕ, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3);
      let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t); let b := fun j t : ℕ => w (n-p j t);
      (∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ))) =
      (∑ j ∈ Finset.range B, ((∑ s ∈ Finset.range H, a j s * b j s) - (∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t) / (H:ℝ))))
    (h₂ : let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3);
      let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t); let b := fun j t : ℕ => w (n-p j t);
      -(n:ℝ)/64 ≤ (∑ j ∈ Finset.range B, ((∑ s ∈ Finset.range H, a j s * b j s) - (∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t) / (H:ℝ))))
    : (let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3); let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t); let b := fun j t : ℕ => w (n-p j t); -(n:ℝ)/64 ≤ (∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, ∑ t ∈ Finset.range H, (a j s-a j t)*(b j s-b j t)) / (2*(H:ℝ)))) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨K, hK⟩ := h₂
  refine ⟨K, fun k hk => ?_⟩
  rw [h₁ k]
  exact hK k hk
