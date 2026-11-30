import Mathlib

namespace Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2_aux

open Polynomial

noncomputable def toR (P : Polynomial ℤ) : Polynomial ℝ := P.map (Int.castRingHom ℝ)

lemma eval_toR_nat (P : Polynomial ℤ) (n : ℕ) :
    (toR P).eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  simp [toR, Polynomial.eval_map, Int.castRingHom]

lemma natDegree_toR (P : Polynomial ℤ) : (toR P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Int.cast_injective P

lemma leadingCoeff_toR (P : Polynomial ℤ) :
    (toR P).leadingCoeff = ((P.leadingCoeff : ℤ) : ℝ) := by
  rw [toR, Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
  rfl

lemma eventually_one_lt_eval (P : Polynomial ℤ) (hd : 0 < P.natDegree)
    (hlc : (0 : ℤ) < P.leadingCoeff) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ x → 1 < (toR P).eval x := by
  have hnd : 0 < (toR P).natDegree := by
    rw [natDegree_toR]
    exact hd
  have hR0 : toR P ≠ 0 := by
    intro h0
    rw [h0] at hnd
    simp at hnd
  have hdeg : 0 < (toR P).degree := by
    rw [degree_eq_natDegree hR0]
    exact_mod_cast hnd
  have hlcR : (0 : ℝ) < (toR P).leadingCoeff := by
    rw [leadingCoeff_toR]
    exact_mod_cast hlc
  have h := ((toR P).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlcR.le).eventually_gt_atTop 1
  rw [Filter.eventually_atTop] at h
  exact h

end Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2_aux

theorem Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2 :
∀ (x1 : Polynomial ℤ), x1.natDegree = (2 : ℕ) → (0 : ℤ) < x1.leadingCoeff → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (2 : ℤ) < (2 : ℤ) * Polynomial.eval (↑x5) x1 := by
  intro x1 hd hlc
  obtain ⟨M, hM⟩ :=
    Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2_aux.eventually_one_lt_eval x1
      (by rw [hd]; decide) hlc
  refine ⟨⌈M⌉₊, ?_⟩
  intro x5 hx5
  have hMle : M ≤ (x5 : ℝ) := by
    have h1 : (⌈M⌉₊ : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx5
    linarith [Nat.le_ceil M]
  have h1 : (1 : ℝ) < (Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2_aux.toR x1).eval (x5 : ℝ) :=
    hM (x5 : ℝ) hMle
  rw [Conjectures.Cuts.Taskaabe8a6ca80dac39a6b472a2_aux.eval_toR_nat] at h1
  have h2 : (1 : ℤ) < x1.eval (x5 : ℤ) := by exact_mod_cast h1
  linarith
