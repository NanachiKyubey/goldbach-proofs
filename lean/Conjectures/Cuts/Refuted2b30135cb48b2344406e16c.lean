import Mathlib

/-!
# Refutation of `L-goldbach-cut-0b444477dbc48215a373e3a2`

The statement is false.  Take `x2 = 2`, `x4 = 1`, `x6 = 2` (real `2 > 0`, `1 ≤ 1`, `2 * 1 ≤ 2`,
`Even 2`).  Then `x9 = Finset.filter Odd (Finset.Ioo 0 2) = {1}` and
`{x10 ∈ x9 | x10 % 4 = 1} = {1}`, so the left-hand side is `(1 + 2) * 1 = 3`.

On the right-hand side, `x1 k 1` is false for `k = 2` and `k = 3`: a representation
`1 = p + ∑_{i : Fin k} 2 ^ (e_i + 1)` needs `p ≥ 2` (prime) and each summand `≥ 2`, hence
`1 ≥ 2 + 2k ≥ 6`.  So both filtered sets are empty and the right-hand side is `0`.

`3 ≤ 0` is false, so the universally quantified statement does not hold.
-/

def myx1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))

private theorem not_myx1_two_one : ¬ myx1 2 1 := by
  rintro ⟨x3, x4, hp, he⟩
  have hterm : ∀ i : Fin 2, (2 : ℕ) ≤ (2 : ℕ) ^ ((x4 i : ℕ) + 1) := by
    intro i
    have h1 : (1 : ℕ) ≤ (x4 i : ℕ) + 1 := by omega
    calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ ((x4 i : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hsum : (4 : ℕ) ≤ ∑ i : Fin 2, (2 : ℕ) ^ ((x4 i : ℕ) + 1) := by
    calc (4 : ℕ) = ∑ _i : Fin 2, (2 : ℕ) := by simp
      _ ≤ ∑ i : Fin 2, (2 : ℕ) ^ ((x4 i : ℕ) + 1) := Finset.sum_le_sum (fun i _ => hterm i)
  have hp2 : (2 : ℕ) ≤ (x3 : ℕ) := hp.two_le
  omega

private theorem not_myx1_three_one : ¬ myx1 3 1 := by
  rintro ⟨x3, x4, hp, he⟩
  have hterm : ∀ i : Fin 3, (2 : ℕ) ≤ (2 : ℕ) ^ ((x4 i : ℕ) + 1) := by
    intro i
    have h1 : (1 : ℕ) ≤ (x4 i : ℕ) + 1 := by omega
    calc (2 : ℕ) = 2 ^ 1 := rfl
      _ ≤ 2 ^ ((x4 i : ℕ) + 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hsum : (6 : ℕ) ≤ ∑ i : Fin 3, (2 : ℕ) ^ ((x4 i : ℕ) + 1) := by
    calc (6 : ℕ) = ∑ _i : Fin 3, (2 : ℕ) := by simp
      _ ≤ ∑ i : Fin 3, (2 : ℕ) ^ ((x4 i : ℕ) + 1) := Finset.sum_le_sum (fun i _ => hterm i)
  have hp2 : (2 : ℕ) ≤ (x3 : ℕ) := hp.two_le
  omega

theorem Conjectures_Cuts_Task0b444477dbc48215a373e3a2_false :
    ¬ (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∀ (x4 : ℕ),       (1 : ℕ) ≤ x4 →         ∀ (x6 : ℕ),           (2 : ℕ) * x4 ≤ x6 →             Even x6 →               have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x6);               ((1 : ℝ) + x2) * ↑{x10 ∈ x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card ≤ ↑{x10 ∈ Finset.filter (x1 (2 : ℕ)) x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card + ↑{x10 ∈ Finset.filter (x1 (3 : ℕ)) x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card) := by
  classical
  intro h
  have h2 := h 2 (by norm_num) 1 (by norm_num) 2 (by norm_num) (by decide)
  dsimp only at h2
  have hA : ({x10 ∈ Finset.filter Odd (Finset.Ioo (0 : ℕ) 2) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ).card = 1 := by decide
  have hsub : ∀ (p : ℕ → Prop) [DecidablePred p],
      ({x10 ∈ Finset.filter p (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ) ⊆
        {x10 ∈ Finset.filter Odd (Finset.Ioo (0 : ℕ) 2) | x10 % (4 : ℕ) = (1 : ℕ)} := by
    intro p _
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hn1, hn2⟩
  have hc2 : (({x10 ∈ Finset.filter (fun (n : ℕ) => ∃ (x3 : Fin (n + (1 : ℕ))) (x4 : Fin (2 : ℕ) → Fin (n + (1 : ℕ))), Nat.Prime ↑x3 ∧ n = ↑x3 + ∑ x5 : Fin (2 : ℕ), (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ).card) ≤ 1 :=
    le_trans (Finset.card_le_card (hsub _)) (le_of_eq hA)
  have hc3 : (({x10 ∈ Finset.filter (fun (n : ℕ) => ∃ (x3 : Fin (n + (1 : ℕ))) (x4 : Fin (3 : ℕ) → Fin (n + (1 : ℕ))), Nat.Prime ↑x3 ∧ n = ↑x3 + ∑ x5 : Fin (3 : ℕ), (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ).card) ≤ 1 :=
    le_trans (Finset.card_le_card (hsub _)) (le_of_eq hA)
  have hc2R : ((({x10 ∈ Finset.filter (fun (n : ℕ) => ∃ (x3 : Fin (n + (1 : ℕ))) (x4 : Fin (2 : ℕ) → Fin (n + (1 : ℕ))), Nat.Prime ↑x3 ∧ n = ↑x3 + ∑ x5 : Fin (2 : ℕ), (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ).card : ℝ)) ≤ 1 := by exact_mod_cast hc2
  have hc3R : ((({x10 ∈ Finset.filter (fun (n : ℕ) => ∃ (x3 : Fin (n + (1 : ℕ))) (x4 : Fin (3 : ℕ) → Fin (n + (1 : ℕ))), Nat.Prime ↑x3 ∧ n = ↑x3 + ∑ x5 : Fin (3 : ℕ), (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ))) (Finset.filter Odd (Finset.Ioo (0 : ℕ) 2)) | x10 % (4 : ℕ) = (1 : ℕ)} : Finset ℕ).card : ℝ)) ≤ 1 := by exact_mod_cast hc3
  rw [hA] at h2
  have hle := add_le_add hc2R hc3R
  have h3 : (3 : ℝ) ≤ 2 :=
    (by norm_num : (3 : ℝ) ≤ ((1 : ℝ) + 2) * ((1 : ℕ) : ℝ)).trans (h2.trans (hle.trans (by norm_num)))
  linarith

theorem Conjectures.Cuts.Refuted2b30135cb48b2344406e16c : ¬ (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime ↑x3 ∧ x2 = ↑x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (↑(x4 x5) + (1 : ℕ)); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∀ (x4 : ℕ),       (1 : ℕ) ≤ x4 →         ∀ (x6 : ℕ),           (2 : ℕ) * x4 ≤ x6 →             Even x6 →               have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x6);               ((1 : ℝ) + x2) * ↑{x10 ∈ x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card ≤ ↑{x10 ∈ Finset.filter (x1 (2 : ℕ)) x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card + ↑{x10 ∈ Finset.filter (x1 (3 : ℕ)) x9 | x10 % (4 : ℕ) = (1 : ℕ)}.card) := by
  first
  | exact Conjectures_Cuts_Task0b444477dbc48215a373e3a2_false
  | exact not_myx1_three_one
  | exact not_myx1_two_one
