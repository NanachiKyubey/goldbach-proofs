import Mathlib

open scoped BigOperators

-- child 1 zh: 对任意非常数整系数多项式，全部有序三元组等和碰撞数至多为次数乘支撑大小五次方。
-- child 1 en: Bound all ordered triple polynomial collisions by degree times the fifth power of support size.
-- child 2 zh: 支撑大小平方超过尺度的正幂时，证明原来的非重排三元组碰撞界。
-- child 2 en: Prove the original triple collision bound on supports whose squared size exceeds the scale power.

theorem Conjectures.Cuts.Cut0535f9420148ea0e4c3be85c (hfiber : (∀ (P : Polynomial ℤ), 0 < P.natDegree → ∀ A : Finset ℕ,
  let T := Fintype.piFinset (fun _ : Fin 3 => A);
  let V := fun a : Fin 3 → ℕ => ∑ i, P.eval (a i : ℤ);
  ((T.product T).filter (fun z => V z.1=V z.2)).card ≤ P.natDegree*A.card^5)) (hdense : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           x3 ≤ (1 / 2 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8, (↑x8 : ℝ)^x3 < (↑x10.card : ℝ)^2 →                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ))) : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         x3 ≤ (1 : ℝ) →           x3 ≤ (1 / 2 : ℝ) →             ∃ (x7 : ℝ),               (0 : ℝ) < x7 ∧                 ∀ (x8 : ℕ),                   (2 : ℕ) ≤ x8 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x8,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x7 * ↑x8 ^ x3 * ↑x10.card ^ if x1.natDegree = (3 : ℕ) then (4 : ℕ) else (3 : ℕ)) := by
  classical
  intro P hP ε hε hε1 hεhalf
  obtain ⟨C, hC, hDense⟩ := hdense P hP ε hε hε1 hεhalf
  refine ⟨C+(P.natDegree:ℝ), by positivity, ?_⟩
  intro M hM A hA
  let T := Fintype.piFinset (fun _ : Fin 3 => A)
  let V := fun a : Fin 3 → ℕ => ∑ i, P.eval (a i : ℤ)
  let E := (T.product T).filter (fun z => V z.1=V z.2 ∧
    ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ ⇑σ)
  let e : ℕ := if P.natDegree=3 then 4 else 3
  change (E.card:ℝ) ≤ (C+(P.natDegree:ℝ))*(M:ℝ)^ε*(A.card:ℝ)^e
  have hMp : 0 ≤ (M:ℝ)^ε := Real.rpow_nonneg (Nat.cast_nonneg M) ε
  by_cases hs : (A.card:ℝ)^2 ≤ (M:ℝ)^ε
  · have hsub : E ⊆ (T.product T).filter (fun z => V z.1=V z.2) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩
    have hc := (Finset.card_le_card hsub).trans (hfiber P (by omega) A)
    have hcr : (E.card:ℝ) ≤ (P.natDegree:ℝ)*(A.card:ℝ)^5 := by exact_mod_cast hc
    have he : 3 ≤ e := by dsimp [e]; split_ifs <;> norm_num
    have hpow : (A.card:ℝ)^3 ≤ (A.card:ℝ)^e := by
      by_cases hz : A.card=0
      · simp [hz, Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0<3) he)]
      · apply pow_le_pow_right₀
        · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        · exact he
    calc
      _ ≤ (P.natDegree:ℝ)*(A.card:ℝ)^5 := hcr
      _ = (P.natDegree:ℝ)*(A.card:ℝ)^2*(A.card:ℝ)^3 := by ring
      _ ≤ (P.natDegree:ℝ)*(M:ℝ)^ε*(A.card:ℝ)^3 := by gcongr
      _ ≤ (P.natDegree:ℝ)*(M:ℝ)^ε*(A.card:ℝ)^e :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hMp)
      _ ≤ _ := by gcongr; linarith
  · have hd := hDense M hM A hA (lt_of_not_ge hs)
    change (E.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^e at hd
    exact hd.trans (by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
