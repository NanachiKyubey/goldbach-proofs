import Mathlib

/-!
# Premise 1/2 of the four-sevenths exceptional-set cut

The counted family `x8` is a subset of `(x6.product x6).product (x6.product x6)`, so its
cardinality is at most `x6.card ^ 4 = x7 ^ 2`.  On the prescribed range `2 ≤ x2 ≤ 10 ^ 12`
the weight `x5 = (log x2) ^ 2` is bounded by `(10 ^ 12) ^ 2 = 10 ^ 24`, so the inequality
holds with the constant `x1 = 10 ^ 24`; no analytic input is needed.
-/

namespace Conjectures.Cuts

namespace Task93792ef2eab592cd5e857dee_aux

theorem card_quad_le (S : Finset ℕ)
    (T : Finset ((ℕ × ℕ) × ℕ × ℕ)) (hT : T ⊆ (S.product S).product (S.product S)) :
    T.card ≤ S.card ^ 4 := by
  calc T.card ≤ ((S.product S).product (S.product S)).card := Finset.card_le_card hT
    _ = (S.card * S.card) * (S.card * S.card) := by simp [Finset.card_product]
    _ = S.card ^ 4 := by ring

end Task93792ef2eab592cd5e857dee_aux

theorem Task93792ef2eab592cd5e857dee :
    ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℝ),       (2 : ℝ) ≤ x2 →         x2 ≤ (10 : ℝ) ^ (12 : ℕ) →           have x5 : ℝ := Real.log x2 ^ (2 : ℕ);           have x6 : Finset ℕ := {x6 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * x5) / (2 : ℝ)⌋₊ | Nat.Prime x6 ∧ Odd x6};           have x7 : ℝ := ↑x6.card ^ (2 : ℕ);           have x8 : Finset ((ℕ × ℕ) × ℕ × ℕ) := {x8 ∈ (x6.product x6).product (x6.product x6) | x8.1.1 < x8.1.2 ∧ x8.1.2 < x8.2.1 ∧ x8.2.1 < x8.2.2 ∧ x8.1.1 + x8.2.2 = x8.1.2 + x8.2.1};           ↑x8.card * x5 ≤ x1 * (x7 * x5 + x7 ^ (2 : ℕ)) := by
  refine ⟨(10 : ℝ) ^ (24 : ℕ), by positivity, ?_⟩
  intro x2 h2 h12
  dsimp only
  set L : ℝ := Real.log x2 ^ (2 : ℕ)
  set S : Finset ℕ :=
    {x6 ∈ Finset.Ioc ⌊x2 / (2 : ℝ)⌋₊ ⌊(x2 + (123 : ℝ) * L) / (2 : ℝ)⌋₊ |
      Nat.Prime x6 ∧ Odd x6}
  set T : Finset ((ℕ × ℕ) × ℕ × ℕ) :=
    {x8 ∈ (S.product S).product (S.product S) |
      x8.1.1 < x8.1.2 ∧ x8.1.2 < x8.2.1 ∧ x8.2.1 < x8.2.2 ∧ x8.1.1 + x8.2.2 = x8.1.2 + x8.2.1}
  have hT : T ⊆ (S.product S).product (S.product S) := Finset.filter_subset _ _
  have hcard : T.card ≤ S.card ^ 4 :=
    Task93792ef2eab592cd5e857dee_aux.card_quad_le S T hT
  have hcardR : ((T.card : ℕ) : ℝ) ≤ ((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    have h : ((T.card : ℕ) : ℝ) ≤ ((S.card ^ 4 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hpow : ((S.card ^ 4 : ℕ) : ℝ) = ((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by push_cast; ring
    linarith
  have hx2pos : (0 : ℝ) < x2 := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log x2 := Real.log_nonneg (by linarith)
  have hlog : Real.log x2 ≤ (10 : ℝ) ^ (12 : ℕ) := by
    have h := Real.log_le_sub_one_of_pos hx2pos
    linarith
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hL1 : L ≤ (10 : ℝ) ^ (24 : ℕ) := by
    have : L = Real.log x2 * Real.log x2 := by dsimp [L]; ring
    nlinarith
  have hA0 : (0 : ℝ) ≤ ((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
  calc ((T.card : ℕ) : ℝ) * L
      ≤ (((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) * L := by nlinarith
    _ ≤ (((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) * (10 : ℝ) ^ (24 : ℕ) := by nlinarith
    _ ≤ (10 : ℝ) ^ (24 : ℕ) * (((S.card : ℝ) ^ (2 : ℕ)) * L + ((S.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) := by
        nlinarith

end Conjectures.Cuts
