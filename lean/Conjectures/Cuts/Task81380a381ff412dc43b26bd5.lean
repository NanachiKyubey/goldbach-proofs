import Mathlib
import Conjectures.Cuts.Task8602eac833432e418e0cb523

open Conjectures.Cuts.Task8602eac833432e418e0cb523_aux

private theorem denseDifference (M : ℕ) (hM : 2 ≤ M) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 M) (ε : ℝ) (hlarge : 1 < ε)
    (hs : ¬ (A.card : ℝ) ≤ (M : ℝ) ^ (ε / 2)) :
    (((A ×ˢ A).image (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2)).card : ℝ) ≤
      2 * (M : ℝ) ^ (ε / 2) * A.card := by
  classical
  have hsub : (A ×ˢ A).image (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2) ⊆
      Finset.Ioc (-(M : ℤ)) (M : ℤ) := by
    intro d hd
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨ha1, haM⟩ := Finset.mem_Icc.mp (hA ha)
    obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp (hA hb)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hd : ((A ×ˢ A).image (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2)).card ≤ 2 * M := by
    have hc := Finset.card_le_card hsub
    rw [Int.card_Ioc] at hc
    omega
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hpow : (M : ℝ) ≤ (M : ℝ) ^ ε := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hm hlarge.le)
  have hsplit : (M : ℝ) ^ ε = (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < M)]
    congr 1
    ring
  rw [hsplit] at hpow
  have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge hs)
    (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ (ε / 2))
  have hcard : (((A ×ˢ A).image (fun z : ℕ × ℕ => (z.1 : ℤ) - z.2)).card : ℝ) ≤ 2 * M := by
    exact_mod_cast hd
  calc
    _ ≤ 2 * (M : ℝ) := hcard
    _ ≤ 2 * ((M : ℝ) ^ (ε / 2) * A.card) := by linarith [hpow.trans hprod]
    _ = _ := by ring


theorem Conjectures.Cuts.Task81380a381ff412dc43b26bd5 : (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (1 : ℝ) < x3 →         (0 : ℝ) < x3 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x7,                     have x11 : ℕ → ℤ := fun (x11 : ℕ) => Polynomial.eval (↑x11) x1;                     have x12 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (4 : ℕ)) => x9;                     have x13 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (4 : ℕ) → ℕ) => ∑ x14 : Fin (4 : ℕ), x11 (x13 x14);                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Fin (4 : ℕ) × Fin (4 : ℕ)), x14.1 x15.1 ≠ x14.2 x15.2};                     have x15 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x15 ∈ x14 | ∀ (x16 x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x16.1 ≠ x16.2 → x17.1 ≠ x17.2 → x15.1 x16.1 + x15.1 x16.2 ≠ x15.2 x17.1 + x15.2 x17.2 ∧ x15.1 x16.1 ^ (2 : ℕ) + x15.1 x16.2 ^ (2 : ℕ) ≠ x15.2 x17.1 ^ (2 : ℕ) + x15.2 x17.2 ^ (2 : ℕ)};                     let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)), x11 (x16.1 x17.1) = x11 (x16.2 x17.2);                     let x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x17 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x19 : Fin (4 : ℕ) × Fin (4 : ℕ)), x18.1 ≠ x18.2 ∧ x19.1 ≠ x19.2 ∧ x11 (x17.1 x18.1) + x11 (x17.1 x18.2) = x11 (x17.2 x19.1) + x11 (x17.2 x19.2);                     ↑{x18 ∈ x15 | ¬x16 x18 ∧ ¬x17 x18}.card ≤ x6 * ↑x7 ^ x3 * ↑x9.card ^ (5 : ℕ)) := by
  classical
  intro P hP ε hlarge hε
  obtain ⟨D, hD, htau⟩ := divisor_bound (show 0 < ε / 12 by linarith)
  let C := max 3 (smallDiffConst P ε * D ^ 2)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _), ?_⟩
  intro M hM A hA
  let T := Fintype.piFinset fun _ : Fin 4 => A
  let w (v : Fin 4 → ℕ) : ℤ := ∑ j, P.eval (v j : ℤ)
  let allPairs := (T.product T).filter (fun z => w z.1 = w z.2)
  have total : (allPairs.card : ℝ) ≤ C * (M : ℝ)^ε * (A.card : ℝ)^5 := by
    by_cases hs : (A.card : ℝ) ≤ (M : ℝ)^(ε / 2)
    · have hb := sparse_branch_bound P hP M hM ε hε A hs
      exact hb.trans (by gcongr; exact le_max_left _ _)
    · have hd := denseDifference M hM A hA ε hlarge hs
      have hb := small_diff_branch_bound P hP M hM ε hε A hA hd D hD htau
      exact hb.trans (by gcongr; exact le_max_right _ _)
  refine le_trans ?_ total
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  have h1 := (Finset.mem_filter.mp hz).1
  have h2 := (Finset.mem_filter.mp h1).1
  obtain ⟨hT, hw, _⟩ := Finset.mem_filter.mp h2
  exact Finset.mem_filter.mpr ⟨hT, hw⟩
