import Conjectures.Goldbach.DigitalMovingAlphabets
import Mathlib

theorem Conjectures.Cuts.Task7e757c85bea85160b874999b :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 : ℕ | x9 ∈ {x10 ∈ Finset.range (x1 ^ x8) | ∀ x11 < x8, Nat.mod (x10 / x1 ^ x11) x1 ∈ x3} ∧ Even x9 ∧ ¬∃ (x10 : ℕ) (x11 : ℕ), Nat.Prime x10 ∧ Nat.Prime x11 ∧ x10 + x11 = x9}.ncard ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.range (x1 ^ x8) | ∀ x10 < x8, Nat.mod (x9 / x1 ^ x10) x1 ∈ x3}.card) ^ ((1 : ℝ) - x6) := by
  classical
  intro b hb D hDsub hDcard
  obtain ⟨δ, C, hδ0, hδ1, hC0, hmain⟩ := Conjectures.Goldbach.DigitalMovingAlphabets b hb
  refine ⟨δ, C, hδ0, hδ1, hC0, fun k => ?_⟩
  have hk := hmain k (fun _ => D) (fun _ _ => ⟨hDsub, hDcard⟩)
  dsimp only at hk
  set S : Finset ℕ := (Finset.range (b ^ k)).filter (fun n => ∀ i < k, Nat.mod (n / b ^ i) b ∈ D)
  have hset :
      {x9 : ℕ | x9 ∈ S ∧ Even x9 ∧ ¬∃ x10 x11 : ℕ, Nat.Prime x10 ∧ Nat.Prime x11 ∧ x10 + x11 = x9} =
      ↑(S.filter (fun n => Even n ∧ ¬∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  rw [hset, Set.ncard_coe_finset]
  exact hk
