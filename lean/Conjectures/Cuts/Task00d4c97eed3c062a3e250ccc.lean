import Mathlib

theorem Conjectures.Cuts.Task00d4c97eed3c062a3e250ccc : (∀ (x1 : Finset ℕ),   have x2 : Finset (ℕ × ℕ × ℕ) := {x2 ∈ x1 ×ˢ x1 ×ˢ x1 | x2.1 < x2.2.1 ∧ x2.2.1 < x2.2.2 ∧ x2.2.2 + (x2.2.1 - x2.1) ∈ x1};   have x3 : Finset ℕ := Finset.image (fun (x3 : ℕ × ℕ) => x3.1 + x3.2) (x1 ×ˢ x1);   have x4 : ℕ → ℝ := fun (x4 : ℕ) => ↑{x5 ∈ x1 | x5 < x4 - x5 ∧ x4 - x5 ∈ x1}.card;   ↑x2.card ≤ ∑ x5 ∈ x3, x4 x5 * (x4 x5 - (1 : ℝ))) := by
  intro A
  dsimp only
  -- Each (a, b, c) maps to the sum s = b + c with the two distinct representations a and b.
  have key : ({t ∈ A ×ˢ A ×ˢ A | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A}).card
      ≤ ((Finset.image (fun q : ℕ × ℕ => q.1 + q.2) (A ×ˢ A)).sigma
          (fun s => ({x ∈ A | x < s - x ∧ s - x ∈ A}).offDiag)).card := by
    apply Finset.card_le_card_of_injOn
      (fun t => (⟨t.2.2 + t.2.1, (t.1, t.2.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
    · intro t ht
      obtain ⟨a, b, c⟩ := t
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at ht
      obtain ⟨⟨ha, hb, hc⟩, hab, hbc, hd⟩ := ht
      have e1 : c + b - a = c + (b - a) := by omega
      have e2 : c + b - b = c := by omega
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_image, Finset.mem_product,
        Finset.mem_offDiag, Finset.mem_filter]
      refine ⟨⟨(b, c), ⟨hb, hc⟩, by simp [add_comm]⟩, ⟨ha, by omega, by rw [e1]; exact hd⟩,
        ⟨hb, by omega, by rw [e2]; exact hc⟩, by omega⟩
    · intro t _ u _ h
      obtain ⟨a, b, c⟩ := t
      obtain ⟨a', b', c'⟩ := u
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h
      obtain ⟨hs, ha, hb⟩ := h
      subst ha
      subst hb
      have hc : c = c' := by omega
      subst hc
      rfl
  rw [Finset.card_sigma] at key
  have key' : (({t ∈ A ×ˢ A ×ˢ A | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 + (t.2.1 - t.1) ∈ A}).card : ℝ)
      ≤ ∑ s ∈ Finset.image (fun q : ℕ × ℕ => q.1 + q.2) (A ×ˢ A),
          ((({x ∈ A | x < s - x ∧ s - x ∈ A}).offDiag).card : ℝ) := by
    exact_mod_cast key
  refine key'.trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring
