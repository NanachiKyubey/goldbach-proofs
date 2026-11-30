import Mathlib

namespace Conjectures.Cuts.Task7ae832aa9460662f1baee0cf_aux

theorem pair_card_le_sum_fiber (x1 : Finset (Fin (4 : ℕ) → ℕ))
    (x2 : (Fin (4 : ℕ) → ℕ) → ℤ) (x3 : ℕ)
    (h : ∀ (x4 : ℤ), {x5 ∈ x1 | x2 x5 = x4}.card ≤ x3) :
    {x5 ∈ x1.product x1 | x2 x5.1 = x2 x5.2}.card ≤ x3 * x1.card := by
  classical
  let G : (Fin (4 : ℕ) → ℕ) → Finset (Fin (4 : ℕ) → ℕ) :=
    fun a => x1.filter (fun b => x2 b = x2 a)
  have hG : ∀ a ∈ x1, (G a).card ≤ x3 := fun a _ => h (x2 a)
  have hle : {x5 ∈ x1.product x1 | x2 x5.1 = x2 x5.2}.card ≤ (x1.sigma G).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hmem := Finset.mem_product.mp hp'.1
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hmem.1, ?_⟩)
      exact Finset.mem_filter.mpr ⟨hmem.2, hp'.2.symm⟩
    · intro p _ q _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
  calc
    {x5 ∈ x1.product x1 | x2 x5.1 = x2 x5.2}.card ≤ (x1.sigma G).card := hle
    _ = ∑ a ∈ x1, (G a).card := Finset.card_sigma x1 G
    _ ≤ ∑ _a ∈ x1, x3 := Finset.sum_le_sum hG
    _ = x1.card * x3 := by simp
    _ = x3 * x1.card := Nat.mul_comm _ _

end Conjectures.Cuts.Task7ae832aa9460662f1baee0cf_aux

theorem Conjectures.Cuts.Task7ae832aa9460662f1baee0cf :
    ∀ (x1 : Finset (Fin (4 : ℕ) → ℕ)) (x2 : (Fin (4 : ℕ) → ℕ) → ℤ) (x3 : ℕ),
      (∀ (x4 : ℤ), {x5 ∈ x1 | x2 x5 = x4}.card ≤ x3) →
      {x5 ∈ x1.product x1 | x2 x5.1 = x2 x5.2}.card ≤ x3 * x1.card := by
  intro x1 x2 x3 h
  exact Conjectures.Cuts.Task7ae832aa9460662f1baee0cf_aux.pair_card_le_sum_fiber x1 x2 x3 h
