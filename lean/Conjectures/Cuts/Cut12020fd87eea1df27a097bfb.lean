import Mathlib

open scoped BigOperators

set_option maxHeartbeats 800000 in
/-- Split cubic quadruple collisions by equal-size proper subsums of polynomial values. -/
theorem Conjectures.Cuts.Cut12020fd87eea1df27a097bfb :
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun a : ℕ => P.eval (a : ℤ);
    let S := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    (↑((B.product B).filter (fun z => S z.1 = S z.2 ∧ (∃ i j : Fin 4, f (z.1 i) = f (z.2 j)))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun a : ℕ => P.eval (a : ℤ);
    let S := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    (↑((B.product B).filter (fun z => S z.1 = S z.2 ∧ (∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ f (z.1 i) + f (z.1 j) = f (z.2 k) + f (z.2 l)))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
    let B := Fintype.piFinset (fun _ : Fin 4 => A);
    let f := fun a : ℕ => P.eval (a : ℤ);
    let S := fun x : Fin 4 → ℕ => ∑ i, f (x i);
    (↑((B.product B).filter (fun z => S z.1 = S z.2 ∧
      (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
      (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
      (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)))).card : ℝ) ≤
      C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5) →
  (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   have x12 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2};                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x12 | ∀ (x14 x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 ≠ x14.2 → x15.1 ≠ x15.2 → x13.1 x14.1 + x13.1 x14.2 ≠ x13.2 x15.1 + x13.2 x15.2 ∧ x13.1 x14.1 ^ (2 : ℕ) + x13.1 x14.2 ^ (2 : ℕ) ≠ x13.2 x15.1 ^ (2 : ℕ) + x13.2 x15.2 ^ (2 : ℕ)};                   have x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Finset ℕ := fun (x14 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => Finset.image x14.1 Finset.univ ∪ Finset.image x14.2 Finset.univ;                   ↑{x15 ∈ x13 | (x14 x15).card = (8 : ℕ)}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) := by
  classical
  intro hone htwo hres P hP ε hε
  obtain ⟨C₁, hC₁, h₁⟩ := hone P hP ε hε
  obtain ⟨C₂, hC₂, h₂⟩ := htwo P hP ε hε
  obtain ⟨C₃, hC₃, h₃⟩ := hres P hP ε hε
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro M hM A hA
  let B := Fintype.piFinset (fun _ : Fin 4 => A)
  let f := fun a : ℕ => P.eval (a : ℤ)
  let S := fun x : Fin 4 → ℕ => ∑ i, f (x i)
  let allPairs := B.product B
  let one := allPairs.filter (fun z => S z.1 = S z.2 ∧
    ∃ i j : Fin 4, f (z.1 i) = f (z.2 j))
  let two := allPairs.filter (fun z => S z.1 = S z.2 ∧
    ∃ i j k l : Fin 4, i ≠ j ∧ k ≠ l ∧ f (z.1 i) + f (z.1 j) = f (z.2 k) + f (z.2 l))
  let residual := allPairs.filter (fun z => S z.1 = S z.2 ∧
    (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8 ∧
    (∀ i j k l : Fin 4, i ≠ j → k ≠ l →
      z.1 i + z.1 j ≠ z.2 k + z.2 l ∧ z.1 i ^ 2 + z.1 j ^ 2 ≠ z.2 k ^ 2 + z.2 l ^ 2) ∧
    (∀ i j : Fin 4, f (z.1 i) ≠ f (z.2 j)) ∧
    (∀ i j k l : Fin 4, i ≠ j → k ≠ l → f (z.1 i) + f (z.1 j) ≠ f (z.2 k) + f (z.2 l)))
  let initial := allPairs.filter (fun z => S z.1 = S z.2 ∧
    ∀ ij : Fin 4 × Fin 4, z.1 ij.1 ≠ z.2 ij.2)
  let noPair := initial.filter (fun z => ∀ ij kl : Fin 4 × Fin 4,
    ij.1 ≠ ij.2 → kl.1 ≠ kl.2 →
    z.1 ij.1 + z.1 ij.2 ≠ z.2 kl.1 + z.2 kl.2 ∧
    z.1 ij.1 ^ 2 + z.1 ij.2 ^ 2 ≠ z.2 kl.1 ^ 2 + z.2 kl.2 ^ 2)
  let frozen := noPair.filter (fun z =>
    (Finset.image z.1 Finset.univ ∪ Finset.image z.2 Finset.univ).card = 8)
  change (frozen.card : ℝ) ≤ (C₁ + C₂ + C₃) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5
  have hcover : frozen ⊆ (one ∪ two) ∪ residual := by
    intro z hz
    obtain ⟨hz, hcard⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz, hpair⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz, htotal, _⟩ := Finset.mem_filter.mp hz
    by_cases hsingle : ∃ i j : Fin 4, f (z.1 i) = f (z.2 j)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hz, htotal, hsingle⟩))
    by_cases hdouble : ∃ i j k l : Fin 4,
      i ≠ j ∧ k ≠ l ∧ f (z.1 i) + f (z.1 j) = f (z.2 k) + f (z.2 l)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hz, htotal, hdouble⟩))
    · apply Finset.mem_union_right _
      exact Finset.mem_filter.mpr ⟨hz, htotal, hcard,
        (fun i j k l hij hkl => hpair (i,j) (k,l) hij hkl),
        (fun i j h => hsingle ⟨i,j,h⟩),
        (fun i j k l hij hkl h => hdouble ⟨i,j,k,l,hij,hkl,h⟩)⟩
  have hcoverCard : frozen.card ≤ one.card + two.card + residual.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h₁Box := h₁ M hM A hA
  have h₂Box := h₂ M hM A hA
  have h₃Box := h₃ M hM A hA
  change (one.card : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 at h₁Box
  change (two.card : ℝ) ≤ C₂ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 at h₂Box
  change (residual.card : ℝ) ≤ C₃ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 at h₃Box
  calc
    _ ≤ (one.card : ℝ) + two.card + residual.card := by exact_mod_cast hcoverCard
    _ ≤ _ := by
      nlinarith only [h₁Box, h₂Box, h₃Box]
