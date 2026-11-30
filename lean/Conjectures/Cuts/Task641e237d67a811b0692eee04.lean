import Mathlib
import Conjectures.Cuts.Taskc1374e5a144c390fd55782fc

theorem Conjectures.Cuts.Task641e237d67a811b0692eee04 : (∀ (x1 : Polynomial ℤ), x1.natDegree = (3 : ℕ) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (3 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, ↑{x10 ∈ (Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8).product (Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8) | ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑(x10.1 x11)) x1 = ∑ x11 : Fin (3 : ℕ), Polynomial.eval (↑(x10.2 x11)) x1 ∧ (∀ (x11 : Equiv.Perm (Fin (3 : ℕ))), x10.2 ≠ x10.1 ∘ ⇑x11) ∧ ∑ x11 : Fin (3 : ℕ), x10.1 x11 ≠ ∑ x11 : Fin (3 : ℕ), x10.2 x11}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C, hC, h⟩ :=
    Conjectures.Cuts.Taskc1374e5a144c390fd55782fc P hP.ge hP ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM A hA
  let T := Fintype.piFinset (fun _ : Fin 3 => A)
  let value (v : Fin 3 → ℕ) := ∑ i, P.eval (v i : ℤ)
  let indexSum (v : Fin 3 → ℕ) := ∑ i, v i
  let off (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : Prop :=
    ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ
  have hcard : ((T.product T).filter (fun z =>
      value z.1 = value z.2 ∧ off z ∧ indexSum z.1 ≠ indexSum z.2)).card ≤
      ((T.product T).filter (fun z => value z.1 = value z.2 ∧ off z)).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzT, heq, hperm, _⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzT, heq, hperm⟩
  exact (Nat.cast_le.mpr hcard).trans (h M (by omega) A hA)
