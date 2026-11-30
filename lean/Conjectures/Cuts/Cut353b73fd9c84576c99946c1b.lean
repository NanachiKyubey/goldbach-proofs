import Mathlib

open scoped BigOperators

set_option maxHeartbeats 800000 in
/-- Separate near-equal displacements and supports with a small two-fold difference set. -/
theorem Conjectures.Cuts.Cut353b73fd9c84576c99946c1b :
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let D := fun (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (i j k l : Fin 4) =>
      (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs;
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ (D z i j k l : ℝ) ≤ (M : ℝ) ^ (ε / 3))).card : ℝ) ≤
       C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let sums := (A.product A).image (fun p => (p.1 : ℤ) + p.2);
    let H := ((sums.product sums).image (fun p => p.1 - p.2)).card;
    (H : ℝ) ≤ (M : ℝ) ^ (ε / 2) * (A.card : ℝ) →
    (↑((B.product B).filter (fun z => W z.1 = W z.2)).card : ℝ) ≤
       C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun n : ℕ => P.eval (n : ℤ);
    let W := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    let D := fun (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (i j k l : Fin 4) =>
      (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs;
    let sums := (A.product A).image (fun p => (p.1 : ℤ) + p.2);
    let H := ((sums.product sums).image (fun p => p.1 - p.2)).card;
    (M : ℝ) ^ (ε / 2) * (A.card : ℝ) < (H : ℝ) →
    (↑((B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
      (M : ℝ) ^ (ε / 2) < ((∑ i, (z.1 i : ℤ)) - ∑ i, (z.2 i : ℤ)).natAbs ∧
      ∀ i j k l : Fin 4, i ≠ j → k ≠ l → (M : ℝ) ^ (ε / 3) < (D z i j k l : ℝ))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   let x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11 : ℤ) x1;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x11 (x12 x13);                   let x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), (↑(x13 x14) : ℤ);                   (↑x6 : ℝ) ^ (x3 / (2 : ℝ)) < (↑x8.card : ℝ) → (↑{x15 ∈ x10.product x10 | x12 x15.1 = x12 x15.2 ∧ (Finset.image x15.1 Finset.univ ∪ Finset.image x15.2 Finset.univ).card = (8 : ℕ) ∧ (∀ (x16 x17 x18 x19 : Fin (4 : ℕ)), x16 ≠ x17 → x18 ≠ x19 → x15.1 x16 + x15.1 x17 ≠ x15.2 x18 + x15.2 x19 ∧ x15.1 x16 ^ (2 : ℕ) + x15.1 x17 ^ (2 : ℕ) ≠ x15.2 x18 ^ (2 : ℕ) + x15.2 x19 ^ (2 : ℕ)) ∧ (∀ (x16 x17 : Fin (4 : ℕ)), x11 (x15.1 x16) ≠ x11 (x15.2 x17)) ∧ (∀ (x16 x17 x18 x19 : Fin (4 : ℕ)), x16 ≠ x17 → x18 ≠ x19 → x11 (x15.1 x16) + x11 (x15.1 x17) ≠ x11 (x15.2 x18) + x11 (x15.2 x19)) ∧ (↑x6 : ℝ) ^ (x3 / (2 : ℝ)) < (↑(x13 x15.1 - x13 x15.2).natAbs : ℝ)}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro hnear hsmall hboth P hP ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hnear P hP ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := hsmall P hP ε hε
  obtain ⟨C₃, hC₃, h₃⟩ := hboth P hP ε hε
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro M hM A hA
  dsimp only
  intro _hA₀
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  let f := fun n : ℕ => P.eval (n : ℤ)
  let W := fun x : Fin 4 → ℕ => ∑ i, f (x i)
  let D := fun (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) (i j k l : Fin 4) =>
    (((z.1 i : ℤ) - z.2 k) - ((z.1 j : ℤ) - z.2 l)).natAbs
  let sums := (A.product A).image (fun p => (p.1 : ℤ) + p.2)
  let H := ((sums.product sums).image (fun p => p.1 - p.2)).card
  let frozen := (B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
      (M : ℝ) ^ (ε / 2) < ((∑ i, (z.1 i : ℤ)) - ∑ i, (z.2 i : ℤ)).natAbs)
  let near := (B.product B).filter (fun z => W z.1 = W z.2 ∧
    (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
    ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ (D z i j k l : ℝ) ≤ (M : ℝ) ^ (ε / 3))
  let whole := (B.product B).filter (fun z => W z.1 = W z.2)
  let transverse := (B.product B).filter (fun z => W z.1 = W z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)) ∧
      (M : ℝ) ^ (ε / 2) < ((∑ i, (z.1 i : ℤ)) - ∑ i, (z.2 i : ℤ)).natAbs ∧
    ∀ i j k l : Fin 4, i ≠ j → k ≠ l → (M : ℝ) ^ (ε / 3) < (D z i j k l : ℝ))
  change (frozen.card : ℝ) ≤ (C₁ + C₂ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
  by_cases hlow : (H : ℝ) ≤ (M : ℝ) ^ (ε / 2) * (A.card : ℝ)
  · have hincl : frozen ⊆ whole := by
      intro z hz
      obtain ⟨hz, hEq, _⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hz, hEq⟩
    have h₂Box : (whole.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := h₂ M hM A hA hlow
    calc
      _ ≤ (whole.card : ℝ) := by exact_mod_cast Finset.card_le_card hincl
      _ ≤ _ := h₂Box
      _ ≤ _ := by gcongr; linarith
  · have hcover : frozen ⊆ near ∪ transverse := by
      intro z hz
      obtain ⟨hz, hEq, hcard, hpair, hvalue, hpairValue, hL⟩ := Finset.mem_filter.mp hz
      by_cases hb : ∃ i j k l : Fin 4,
        i ≠ j ∧ k ≠ l ∧ (D z i j k l : ℝ) ≤ (M : ℝ) ^ (ε / 3)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hEq, hvalue, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hz, hEq, hcard, hpair, hvalue, hpairValue, hL,
            fun i j k l hij hkl => lt_of_not_ge fun hx => hb ⟨i,j,k,l,hij,hkl,hx⟩⟩)
    have hcard : frozen.card ≤ near.card + transverse.card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h₁Box : (near.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := h₁ M hM A hA
    have h₃Box : (transverse.card : ℝ) ≤ C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 :=
      h₃ M hM A hA (lt_of_not_ge hlow)
    calc
      _ ≤ (near.card : ℝ) + transverse.card := by exact_mod_cast hcard
      _ ≤ (C₁ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by nlinarith only [h₁Box, h₃Box]
      _ ≤ _ := by gcongr; linarith
