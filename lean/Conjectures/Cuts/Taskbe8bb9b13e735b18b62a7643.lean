import Mathlib

namespace Conjectures.Cuts.Taskbe8bb9b13e735b18b62a7643_aux

/-- The number of ordered pairs of triples drawn from a finite set of natural
numbers is at most the sixth power of the size of that set. -/
private lemma card_pairs_le (s : Finset ℕ) :
    ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥s) × (Fin (3 : ℕ) → ↥s))).card : ℝ)
      ≤ (s.card : ℝ) ^ 3 * (s.card : ℝ) ^ 3 := by
  have h : ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥s) × (Fin (3 : ℕ) → ↥s))).card : ℝ)
      = (s.card : ℝ) ^ 3 * (s.card : ℝ) ^ 3 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq h

/-- A subset of `Finset.Icc 1 n` has at most `n` elements. -/
private lemma card_subset_Icc (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.Icc (1 : ℕ) n) :
    s.card ≤ n := by
  calc s.card ≤ (Finset.Icc (1 : ℕ) n).card := Finset.card_le_card hs
    _ = n := by simp

private lemma main_bound (n : ℕ) (hn : (2 : ℕ) ≤ n) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc (1 : ℕ) n) (e : ℝ) (he : (3 : ℝ) ≤ e) :
    ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥s) × (Fin (3 : ℕ) → ↥s))).card : ℝ)
      ≤ (1 : ℝ) * (n : ℝ) ^ e * (s.card : ℝ) ^ (3 : ℕ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsle : (s.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast card_subset_Icc n s hs
  have hpow : (s.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
    exact pow_le_pow_left₀ (by positivity) hsle 3
  have hrpow : (n : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hn1 he
  have h3 : ((n : ℝ) ^ 3 : ℝ) = (n : ℝ) ^ (3 : ℝ) := by norm_num
  calc ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥s) × (Fin (3 : ℕ) → ↥s))).card : ℝ)
      ≤ (s.card : ℝ) ^ 3 * (s.card : ℝ) ^ 3 := card_pairs_le s
    _ ≤ (n : ℝ) ^ 3 * (s.card : ℝ) ^ 3 := by
        exact mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (n : ℝ) ^ (3 : ℝ) * (s.card : ℝ) ^ (3 : ℕ) := by rw [h3]
    _ ≤ (n : ℝ) ^ e * (s.card : ℝ) ^ (3 : ℕ) := by
        exact mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = (1 : ℝ) * (n : ℝ) ^ e * (s.card : ℝ) ^ (3 : ℕ) := by ring

end Conjectures.Cuts.Taskbe8bb9b13e735b18b62a7643_aux

theorem Conjectures.Cuts.Taskbe8bb9b13e735b18b62a7643 :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (3 : ℝ) ≤ x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : (Fin (3 : ℕ) → ↥x8) → ℤ := fun (x10 : Fin (3 : ℕ) → ↥x8) => ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑↑(x10 x11)) x1;                   have x11 : (Fin (3 : ℕ) → ↥x8) → ℕ := fun (x11 : Fin (3 : ℕ) → ↥x8) => ∑ x12 : Fin (3 : ℕ), ↑(x11 x12);                   have x12 : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8)) := Finset.univ;                   ↑{x13 ∈ x12 | x10 x13.1 = x10 x13.2 ∧ x11 x13.1 ≠ x11 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (3 : ℕ) := by
  intro x1 _ x3 hx3
  refine ⟨1, one_pos, ?_⟩
  intro x6 hx6 x8 hx8
  dsimp only
  refine le_trans ?_ (Conjectures.Cuts.Taskbe8bb9b13e735b18b62a7643_aux.main_bound x6 hx6 x8 hx8 x3 hx3)
  have hsub : ∀ (t : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8))),
      (t.card : ℝ) ≤
        ((Finset.univ : Finset ((Fin (3 : ℕ) → ↥x8) × (Fin (3 : ℕ) → ↥x8))).card : ℝ) :=
    fun t => by exact_mod_cast Finset.card_le_univ t
  exact hsub _
