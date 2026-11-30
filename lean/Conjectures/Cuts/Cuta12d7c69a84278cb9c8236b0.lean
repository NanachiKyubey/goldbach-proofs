import Mathlib

-- child 1 zh: 将每列至多两点的任意标签集补齐为每列恰两点，并构造每列恰删两点的补集。
-- child 1 en: Complete any label set with at most two points per column to exactly two per column, with an explicit two-label complement in each column.
-- child 2 zh: 在无界素数的四条平移抛物线上，直接构造点数至少为 (3/2+d)p 的合法点集，其中 d 为固定正数，并排除整数共线三点。
-- child 2 en: Construct a cap of size at least (3/2+d)p on four translated parabolas for unbounded primes p, with a fixed d greater than zero.

theorem Conjectures.Cuts.Cuta12d7c69a84278cb9c8236b0
    (hFill : ∀ (p : ℕ) (S : Finset (Fin p × Fin 4)),
      (∀ c : Fin p, {u ∈ S | u.1 = c}.card ≤ 2) →
      ∃ (T D : Finset (Fin p × Fin 4)), S ⊆ T ∧ T.card = 2*p ∧
        (∀ z, z ∈ D ↔ z ∉ T) ∧ D.card ≤ 2*p ∧
        ∀ c : Fin p, ∃ i j : Fin 4, i ≠ j ∧ ∀ t : Fin 4, (c,t) ∈ D ↔ t = i ∨ t = j)
    (hCap : ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p ∧
      ∃ A b : ZMod p, A ≠ 0 ∧ ∃ c : Fin 4 → ZMod p, Function.Injective c ∧
      let f : Fin p × Fin 4 → ℕ × ℕ := fun z =>
        (z.1.val, (A*(z.1.val : ZMod p)^2 + b*(z.1.val : ZMod p) + c z.2).val)
      ∃ S : Finset (Fin p × Fin 4),
        (∀ x : Fin p, {u ∈ S | u.1 = x}.card ≤ 2) ∧
        (3/2 + d) * (p : ℝ) ≤ (S.card : ℝ) ∧
        ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S, P ≠ Q → P ≠ R → Q ≠ R →
          (((f Q).1 : ℤ) - (f P).1) * (((f R).2 : ℤ) - (f P).2) ≠
          (((f Q).2 : ℤ) - (f P).2) * (((f R).1 : ℤ) - (f P).1)) :
    (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     ∃ (x7 : Finset (Fin x3 × Fin (4 : ℕ))) (x8 : Finset ((Fin x3 × Fin (4 : ℕ)) × Fin x3 × Fin (4 : ℕ))) (x9 : ℕ),                       (∀ (x10 : Fin x3), ∃ (x11 : Fin (4 : ℕ)) (x12 : Fin (4 : ℕ)), x11 ≠ x12 ∧ ∀ (x13 : Fin (4 : ℕ)), (x10, x13) ∈ x7 ↔ x13 = x11 ∨ x13 = x12) ∧                         x7.card ≤ (2 : ℕ) * x3 ∧                           (↑x9 : ℝ) ≤ ((1 / 2 : ℝ) - x1) * (↑x3 : ℝ) ∧                             (∀ x10 ⊆ x8, (∀ x12 ∈ x10, ∀ x14 ∈ x10, x12.1 = x14.1 ∨ x12.2 = x14.2 → x12 = x14) → x10.card ≤ x9) ∧                               have x10 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x10 : Fin x3 × Fin (4 : ℕ)) => (↑(↑x10.1 : ℕ) : ZMod x3);                               have x11 : Fin x3 × Fin (4 : ℕ) → ZMod x3 := fun (x11 : Fin x3 × Fin (4 : ℕ)) => x4 * x10 x11 ^ (2 : ℕ) + x5 * x10 x11 + x6 x11.2;                               have x12 : Fin x3 × Fin (4 : ℕ) → ℕ × ℕ := fun (x12 : Fin x3 × Fin (4 : ℕ)) => ((↑x12.1 : ℕ), (x11 x12).val);                               have x13 : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Prop := fun (x13 x14 x15 : ℕ × ℕ) => ((↑x14.1 : ℤ) - (↑x13.1 : ℤ)) * ((↑x15.2 : ℤ) - (↑x13.2 : ℤ)) = ((↑x14.2 : ℤ) - (↑x13.2 : ℤ)) * ((↑x15.1 : ℤ) - (↑x13.1 : ℤ));                               ∀ (x14 x15 x16 : Fin x3 × Fin (4 : ℕ)), x14 ≠ x15 → x14 ≠ x16 → x15 ≠ x16 → x13 (x12 x14) (x12 x15) (x12 x16) → x14 ∈ x7 ∨ x15 ∈ x7 ∨ x16 ∈ x7 ∨ ∃ x21 ∈ x8, x21.1 ≠ x21.2 ∧ (x21.1 = x14 ∨ x21.1 = x15 ∨ x21.1 = x16) ∧ (x21.2 = x14 ∨ x21.2 = x15 ∨ x21.2 = x16)) := by
  classical
  obtain ⟨d, hd, hfar⟩ := hCap
  refine ⟨d, hd, ?_⟩
  intro B
  obtain ⟨p, hpB, hp, A, b, hA, c, hc, S, hScols, hsize, hcap⟩ := hfar B
  obtain ⟨T, D, hST, hT, hDT, hDcard, hDcols⟩ := hFill p S hScols
  let W := T \ S
  let E := W.product T
  refine ⟨p, hpB, hp, A, b, hA, c, hc, D, E, W.card, hDcols, hDcard, ?_, ?_, ?_⟩
  · have hSTcard := Finset.card_le_card hST
    change ((T \ S).card : ℝ) ≤ _
    rw [Finset.card_sdiff_of_subset hST, Nat.cast_sub hSTcard, hT]
    push_cast
    linarith
  · intro M hME hmatch
    have hinj : Set.InjOn Prod.fst (M : Set ((Fin p × Fin 4) × (Fin p × Fin 4))) := by
      intro e he f hf heq
      exact hmatch e he f hf (Or.inl heq)
    have hsub : M.image Prod.fst ⊆ W := by
      intro u hu
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_product.mp (hME he)).1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  · intro xOf yOf gridPoint collinear P Q R hPQ hPR hQR hline
    by_cases hPD : P ∈ D
    · exact Or.inl hPD
    by_cases hQD : Q ∈ D
    · exact Or.inr (Or.inl hQD)
    by_cases hRD : R ∈ D
    · exact Or.inr (Or.inr (Or.inl hRD))
    have inT (z : Fin p × Fin 4) (hz : z ∉ D) : z ∈ T := by
      by_contra hn
      exact hz ((hDT z).mpr hn)
    have hPT := inT P hPD
    have hQT := inT Q hQD
    have hRT := inT R hRD
    have hmissing : P ∉ S ∨ Q ∉ S ∨ R ∉ S := by
      by_contra! h
      exact hcap P h.1 Q h.2.1 R h.2.2 hPQ hPR hQR hline
    right
    right
    right
    rcases hmissing with hP | hQ | hR
    · exact ⟨(P,Q), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hPT,hP⟩,hQT⟩,
        hPQ, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨(Q,P), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hQT,hQ⟩,hPT⟩,
        hPQ.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨(R,P), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hRT,hR⟩,hPT⟩,
        hPR.symm, Or.inr (Or.inr rfl), Or.inl rfl⟩
