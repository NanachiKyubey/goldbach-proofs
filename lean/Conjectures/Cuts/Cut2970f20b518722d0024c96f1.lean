import Mathlib

open scoped BigOperators
open Finset

noncomputable section

/-!
# Second-order cut: replace the prime-log weight by von Mangoldt plus an explicit correction

`L-goldbach-cut-756d10db76cd43da7f0162e7` asks for a lower bound on the
central reflected band correlation with the prime-only log weight `w`.
This cut splits it into two independent premises:

* child 1: the same floor, strengthened by `n/1000`, for the von Mangoldt
  weight `Λ`. This is the Goldbach-type input, now in a form that accepts
  circle-method major arcs and prime-power counting.
* child 2: the total correction `ΛPair - R ≤ n/1000`. Since `Λ m - w m`
  is nonzero only on proper prime powers, this is elementary plus the
  Chebyshev/Costa Pereira `psi - theta = O(sqrt x)` estimate, with no
  Goldbach-type input.

The assembly is a single subtraction: `R = ΛPair - Gap ≥ (8951/80000 + 1/1000)n - n/1000`.
Child 1 alone does not imply the parent (`Λ ≥ w` gives `R ≤ ΛPair`, the wrong
direction), so this is not a strengthening cut.
-/

theorem Conjectures.Cuts.Cut2970f20b518722d0024c96f1
    -- child 1 zh: 中心反射带上 von Mangoldt 权重的二元相关下界
    -- child 1 en: Binary von Mangoldt correlation floor on the central reflected band
    (h_Lambda :
      ∃ K : ℕ, ∀ k ≥ K,
        let n : ℕ := 2 ^ k;
        let H : ℕ := 2 ^ (k - k / 4);
        let B : ℕ := 2 ^ (k / 4 - 3);
        let p := fun j t : ℕ => n / 2 + j * H + t;
        8951 * (n : ℝ) / 80000 + (n : ℝ) / 1000 ≤
          ∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H,
            ArithmeticFunction.vonMangoldt (p j s) *
              ArithmeticFunction.vonMangoldt (n - p j s))
    -- child 2 zh: Λ 权重与素数对数权重之差在中心带上的总贡献上界
    -- child 2 en: Total prime-power correction between Λ and w on the central band
    (h_gap :
      ∃ K : ℕ, ∀ k ≥ K,
        let n : ℕ := 2 ^ k;
        let H : ℕ := 2 ^ (k - k / 4);
        let B : ℕ := 2 ^ (k / 4 - 3);
        let p := fun j t : ℕ => n / 2 + j * H + t;
        let w := fun m : ℕ => if Nat.Prime m then Real.log (m : ℝ) else 0;
        (∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H,
            ArithmeticFunction.vonMangoldt (p j s) *
              ArithmeticFunction.vonMangoldt (n - p j s))
          - (∑ j ∈ Finset.range B, ∑ s ∈ Finset.range H,
              w (p j s) * w (n - p j s)) ≤ (n : ℝ) / 1000)
    : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     have x5 : ℕ := (2 : ℕ) ^ x3;     have x6 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));     have x7 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));     have x8 : ℕ → ℕ → ℕ := fun (x8 x9 : ℕ) => x5 / (2 : ℕ) + x8 * x6 + x9;     have x9 : ℕ → ℕ → ℝ := fun (x9 x10 : ℕ) => x1 (x8 x9 x10);     have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x5 - x8 x10 x11);     (8951 : ℝ) * ↑x5 / (80000 : ℝ) ≤ ∑ x11 ∈ Finset.range x7, ∑ x12 ∈ Finset.range x6, x9 x11 x12 * x10 x11 x12) := by
  rcases h_Lambda with ⟨K₁, h₁⟩
  rcases h_gap with ⟨K₂, h₂⟩
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk
  have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
  have hk₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans hk
  have h₁k := h₁ k hk₁
  have h₂k := h₂ k hk₂
  dsimp only at h₁k h₂k ⊢
  linarith

end
