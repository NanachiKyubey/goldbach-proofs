import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat

-- child 1 zh: 二进网格展平恒等式：将反射块内对角双和精确等价为连续区间 [n/2, n/2 + B*H) 上的单重哥德巴赫加权和。
-- child 1 en: Exact 2D-to-1D dyadic-grid flattening identity rewriting the diagonal double sum over range B x range H as a single Goldbach sum over Ico (n/2) (n/2 + B*H).
-- child 2 zh: 展平后的连续区间哥德巴赫加权和减去块均值乘积之和，在逐尺度上满足单侧下界 −n/64。
-- child 2 en: Scale-by-scale one-sided lower bound -n/64 for the flattened interval Goldbach sum minus the sum of cell-mean products.

theorem Conjectures.Cuts.Cute683fa3f5ba0c7492a926996
    (h₁ : let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∀ k : ℕ, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3);
      let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t); let b := fun j t : ℕ => w (n-p j t);
      (∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H, a j s * b j s) =
      ∑ m ∈ Finset.Ico (n/2) (n/2 + B * H), w m * w (n - m))
    (h₂ : let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
      ∃ K : ℕ, ∀ k ≥ K, let n : ℕ := 2^k; let H : ℕ := 2^(k-k/4); let B : ℕ := 2^(k/4-3);
      let p := fun j t : ℕ => n/2+j*H+t; let a := fun j t : ℕ => w (p j t); let b := fun j t : ℕ => w (n-p j t);
      -(n:ℝ)/64 ≤ (∑ m ∈ Finset.Ico (n/2) (n/2 + B * H), w m * w (n - m)) -
        ∑ j ∈ Finset.range B, (∑ s ∈ Finset.range H, a j s) * (∑ t ∈ Finset.range H, b j t) / (H : ℝ))
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     -↑x5 / (64 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, (∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12 - ((∑ x12 ∈ Finset.range x6, x9 x11 x12) * ∑ x12 ∈ Finset.range x6, x10 x11 x12) / ↑x6)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨K, hK⟩ := h₂
  refine ⟨K, fun k hk => ?_⟩
  rw [Finset.sum_sub_distrib, h₁ k]
  exact hK k hk
