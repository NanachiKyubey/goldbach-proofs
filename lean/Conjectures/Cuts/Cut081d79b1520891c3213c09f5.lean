import Mathlib

-- child 1 en: Express the real Fourier pairing of the transfer-recursion sum against any finite set as the exact count of adjacent-distinct digit words landing in that set.
-- child 1 zh: 将转移递推和与任意有限集的傅里叶配对实部精确化简为取值落入该集合的相邻异色数位词个数。
-- child 2 en: Bound the number of adjacent-distinct digit words on alphabets of size at least three evaluating to even Goldbach exceptions by a relative power saving.
-- child 2 zh: 对大小至少为 3 的字母表上取值为偶数哥德巴赫例外数的相邻异色数位词个数给出一致相对幂次节省上界。

open Classical in
theorem Conjectures.Cuts.Cut081d79b1520891c3213c09f5
    (h_fourier : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; ∀ (x4 : ℕ) (x6 : Finset ℕ) (x11 : ℕ) (x14 : Finset ℕ), have x15 : Finset (Fin (x11 + (1 : ℕ)) → ℕ) := Fintype.piFinset (fun (_ : Fin (x11 + (1 : ℕ))) => x6); (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ x14, x1 x13 x12)).re = (↑({f ∈ x15 | (∀ (j : Fin x11), f j.castSucc ≠ f j.succ) ∧ (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) ∈ x14}.card) : ℝ))
    (h_comb : ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), have x15 : Finset (Fin (x11 + (1 : ℕ)) → ℕ) := Fintype.piFinset (fun (_ : Fin (x11 + (1 : ℕ))) => x6); (↑({f ∈ x15 | (∀ (j : Fin x11), f j.castSucc ≠ f j.succ) ∧ (2 : ℕ) ∣ (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) ∧ ¬∃ x16 < (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) + (1 : ℕ), Nat.Prime x16 ∧ Nat.Prime ((∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) - x16)}.card) : ℝ) ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * ((↑x1 : ℝ) * x2)) : ℂ) * Complex.I); have x2 : ℕ → Finset ℕ → ℕ → ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : Finset ℕ) (x4 : ℕ) => Nat.rec (motive := fun (x5 : ℕ) => ℕ → ℝ → ℂ) x1 (fun (x5 : ℕ) (x6 : ℕ → ℝ → ℂ) (x7 : ℕ) (x8 : ℝ) => x1 (x7 * x2 ^ (x5 + (1 : ℕ))) x8 * ∑ x9 ∈ x3 with x9 ≠ x7, x6 x9 x8) x4; let x3 : ℕ → Prop := fun (x3 : ℕ) => Even x3 ∧ ¬∃ x4 < x3 + (1 : ℕ), Nat.Prime x4 ∧ Nat.Prime (x3 - x4); ∀ (x4 : ℕ), (2 : ℕ) ≤ x4 → ∀ x6 ⊆ Finset.range x4, (3 : ℕ) ≤ x6.card → ∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x9 ∧ x9 < (1 : ℝ) ∧ (0 : ℝ) < x10 ∧ ∀ (x11 : ℕ), (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∑ x13 ∈ x6, x2 x4 x6 x11 x13 x12) * (starRingEnd ℂ : ℂ → ℂ) (∑ x13 ∈ Finset.range (x4 ^ (x11 + (1 : ℕ))) with x3 x13, x1 x13 x12)).re ≤ x10 * ((1 : ℝ) + (↑(x6.card * (x6.card - (1 : ℕ)) ^ x11) : ℝ)) ^ ((1 : ℝ) - x9)) := by
  intro x1 x2 x3 x4 hx4 x6 hx6_sub hx6_card
  obtain ⟨x9, x10, hx9_pos, hx9_lt1, hx10_pos, hbound⟩ := h_comb x4 hx4 x6 hx6_sub hx6_card
  refine ⟨x9, x10, hx9_pos, hx9_lt1, hx10_pos, fun x11 => ?_⟩
  let E : Finset ℕ := (Finset.range (x4 ^ (x11 + (1 : ℕ)))).filter x3
  let x15 : Finset (Fin (x11 + (1 : ℕ)) → ℕ) := Fintype.piFinset (fun (_ : Fin (x11 + (1 : ℕ))) => x6)
  have hf := h_fourier x4 x6 x11 E
  dsimp only at hf
  rw [hf]
  have hsub_card :
      ({f ∈ x15 | (∀ (j : Fin x11), f j.castSucc ≠ f j.succ) ∧ (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) ∈ E}.card : ℝ) ≤
      ({f ∈ x15 | (∀ (j : Fin x11), f j.castSucc ≠ f j.succ) ∧ (2 : ℕ) ∣ (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) ∧ ¬∃ x16 < (∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) + (1 : ℕ), Nat.Prime x16 ∧ Nat.Prime ((∑ i : Fin (x11 + (1 : ℕ)), f i * x4 ^ (↑i : ℕ)) - x16)}.card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun f hf_mem => by
      obtain ⟨hf_box, hadj, hf_in⟩ := Finset.mem_filter.mp hf_mem
      obtain ⟨_, heven, hno⟩ := Finset.mem_filter.mp hf_in
      exact Finset.mem_filter.mpr ⟨hf_box, hadj, even_iff_two_dvd.mp heven, hno⟩
  exact le_trans hsub_card (hbound x11)
