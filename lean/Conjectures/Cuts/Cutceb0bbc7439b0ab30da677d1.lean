import Mathlib

open scoped BigOperators

set_option maxHeartbeats 800000 in
/-- Use six free coordinates for sparse supports and a short linear-defect band for the rest. -/
theorem Conjectures.Cuts.Cutceb0bbc7439b0ab30da677d1 :
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧ f (z.1 3) ≠ f (z.2 3))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 6) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let L := fun x : Fin 4 → ℕ => ∑ i, (x i : ℤ);
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧
      ((L z.1 - L z.2).natAbs : ℝ) ≤ (M : ℝ) ^ (ε / 2))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let L := fun x : Fin 4 → ℕ => ∑ i, (x i : ℤ);
    (M : ℝ) ^ (ε / 2) < (A.card : ℝ) →
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
      (M : ℝ) ^ (ε / 2) < ((L z.1 - L z.2).natAbs : ℝ))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   (↑{x13 ∈ x10.product x10 | x12 x13.1 = x12 x13.2 ∧ (Finset.image x13.1 Finset.univ ∪ Finset.image x13.2 Finset.univ).card = (8 : ℕ) ∧ (∀ (x14 x15 x16 x17 : Fin (4 : ℕ)), x14 ≠ x15 → x16 ≠ x17 → x13.1 x14 + x13.1 x15 ≠ x13.2 x16 + x13.2 x17 ∧ x13.1 x14 ^ (2 : ℕ) + x13.1 x15 ^ (2 : ℕ) ≠ x13.2 x16 ^ (2 : ℕ) + x13.2 x17 ^ (2 : ℕ)) ∧ (∀ (x14 x15 : Fin (4 : ℕ)), x11 (x13.1 x14) ≠ x11 (x13.2 x15)) ∧ ∀ (x14 x15 x16 x17 : Fin (4 : ℕ)), x14 ≠ x15 → x16 ≠ x17 → x11 (x13.1 x14) + x11 (x13.1 x15) ≠ x11 (x13.2 x16) + x11 (x13.2 x17)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro hgap hband hlarge P hP ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := hgap P hP (ε / 2) hhalf
  obtain ⟨C₂, hC₂, h₂⟩ := hband P hP ε hε
  obtain ⟨C₃, hC₃, h₃⟩ := hlarge P hP ε hε
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro M hM A hA
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  let f := fun n : ℕ => P.eval (n : ℤ)
  let W := fun x : Fin 4 → ℕ => ∑ i, f (x i)
  let L := fun x : Fin 4 → ℕ => ∑ i, (x i : ℤ)
  let H : ℝ := (M : ℝ) ^ (ε / 2)
  let frozen := (B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)))
  let lastGap := (B.product B).filter (fun z => W z.1 = W z.2 ∧ f (z.1 3) ≠ f (z.2 3))
  let short := (B.product B).filter (fun z => W z.1 = W z.2 ∧ ((L z.1 - L z.2).natAbs : ℝ) ≤ H)
  let long := (B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
    H < ((L z.1 - L z.2).natAbs : ℝ))
  change (frozen.card : ℝ) ≤ (C₁ + C₂ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
  by_cases hsmall : (A.card : ℝ) ≤ H
  · have hsubset : frozen ⊆ lastGap := by
      intro z hz
      obtain ⟨hz, hW, _, _, hval, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, hW, hval 3 3⟩
    have h₁Box := h₁ M hM A hA
    change (lastGap.card : ℝ) ≤ C₁ * H * (A.card : ℝ) ^ 6 at h₁Box
    have hH : H ^ (2 : ℕ) = (M : ℝ) ^ ε := by
      dsimp only [H]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
      congr 1
      ring
    calc
      _ ≤ (lastGap.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
      _ ≤ C₁ * H * (A.card : ℝ) ^ 6 := h₁Box
      _ = C₁ * (H * (A.card : ℝ)) * (A.card : ℝ) ^ 5 := by ring
      _ ≤ C₁ * H ^ 2 * (A.card : ℝ) ^ 5 := by rw [pow_two]; gcongr
      _ ≤ _ := by rw [hH]; gcongr; linarith
  · have hcover : frozen ⊆ short ∪ long := by
      intro z hz
      obtain ⟨hz, hW, hcard, hpair, hs, ht⟩ := Finset.mem_filter.mp hz
      by_cases hshort : ((L z.1 - L z.2).natAbs : ℝ) ≤ H
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hW, hshort⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hz, hW, hcard, hpair, hs, ht, lt_of_not_ge hshort⟩)
    have hcard : frozen.card ≤ short.card + long.card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h₂Box := h₂ M hM A hA
    have h₃Box := h₃ M hM A hA (lt_of_not_ge hsmall)
    change (short.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 at h₂Box
    change (long.card : ℝ) ≤ C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 at h₃Box
    calc
      _ ≤ (short.card : ℝ) + long.card := by exact_mod_cast hcard
      _ ≤ (C₂ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by nlinarith only [h₂Box, h₃Box]
      _ ≤ _ := by gcongr; linarith
