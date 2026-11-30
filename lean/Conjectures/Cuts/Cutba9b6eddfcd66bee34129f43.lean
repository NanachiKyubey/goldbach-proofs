import Mathlib

open Finset

-- child 1 en: Count cubic collisions whose eight entries obey a nonzero relation with coefficients in minus one, zero, or one.
-- child 1 zh: 估计八个坐标之间存在线性关系且系数仅取负一、零、正一的三次多项式碰撞。
-- child 2 en: Bound the far nonpermutation collisions with no such linear relation anywhere among their eight entries.
-- child 2 zh: 估计八个坐标之间不存在上述线性关系的远距非重排碰撞。
theorem Conjectures.Cuts.Cutba9b6eddfcd66bee34129f43
    (hRelation : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset (fun _ : Fin 4 => A)
      let w (x : Fin 4 → ℕ) := ∑ i, P.eval (x i : ℤ)
      let rel (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
        ∃ c : Fin 8 → Fin 3, (∃ i, c i ≠ 1) ∧
          (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 i : ℕ) : ℤ)) = 0
      (((T.product T).filter (fun z => w z.1=w z.2 ∧ rel z)).card : ℝ) ≤
        C*(M : ℝ)^ε*(A.card : ℝ)^5)
    (hResidual : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let D := (8*((∑ r ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (((r+j).choose r : ℤ)*P.coeff (r+j)).natAbs)+1)+1)*8+1
      let T := Fintype.piFinset (fun _ : Fin 4 => A)
      let w (x : Fin 4 → ℕ) := ∑ i, P.eval (x i : ℤ)
      let rel (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
        ∃ c : Fin 8 → Fin 3, (∃ i, c i ≠ 1) ∧
          (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 i : ℕ) : ℤ)) = 0
      let R := (T.product T).filter (fun z => w z.1=w z.2 ∧
        z.1 0 < D*((Finset.univ : Finset (Fin 4)).sup (fun i =>
          max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))+1)^3 ∧
        (¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i = z.1 (e i)) ∧ ¬rel z)
      (R.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ := ((8 : ℕ) * (∑ x10 ∈ Finset.range (4 : ℕ), ∑ x11 ∈ Finset.range (4 : ℕ), ((↑((x10 + x11).choose x10) : ℤ) * (x1.coeff : ℕ → ℤ) (x10 + x11)).natAbs + (1 : ℕ)) + (1 : ℕ)) * (8 : ℕ) + (1 : ℕ);                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;                   let x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x13 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x14 : Fin (6 : ℕ) → Fin (8 : ℕ)) (x15 : Fin (6 : ℕ) → Fin (3 : ℕ)), (∀ (x16 x17 : Fin (6 : ℕ)), x14 x16 = x14 x17 → x16 = x17) ∧ (∃ (x16 : Fin (6 : ℕ)), x15 x16 ≠ (1 : Fin (3 : ℕ))) ∧ ∑ x16 : Fin (6 : ℕ), ((↑(↑(x15 x16) : ℕ) : ℤ) - (1 : ℤ)) * (↑(Fin.append x13.1 x13.2 (x14 x16)) : ℤ) = (0 : ℤ);                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x11.product x11 | x12 x14.1 = x12 x14.2 ∧ x14.1 (0 : Fin (4 : ℕ)) < x10 * ((Finset.univ.sup fun (x15 : Fin (4 : ℕ)) => Max.max ((x14.1 (0 : Fin (4 : ℕ))).dist (x14.1 x15)) ((x14.1 (0 : Fin (4 : ℕ))).dist (x14.2 x15))) + (1 : ℕ)) ^ (3 : ℕ) ∧ (¬∃ (x15 : Equiv.Perm (Fin (4 : ℕ))), ∀ (x16 : Fin (4 : ℕ)), x14.2 x16 = x14.1 ((x15 : Fin (4 : ℕ) → Fin (4 : ℕ)) x16)) ∧ ¬x13 x14};                   (↑x14.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,h⟩ := hRelation P hP ε hε
  obtain ⟨K,hK,h'⟩ := hResidual P hP ε hε
  refine ⟨C+K,by positivity,?_⟩
  intro M hM A hA D T w old R
  let radius (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    (univ : Finset (Fin 4)).sup (fun i =>
      max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))
  let different (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    ¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i=z.1 (e i)
  let rel (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
    ∃ c : Fin 8 → Fin 3, (∃ i, c i ≠ 1) ∧
      (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 i : ℕ) : ℤ)) = 0
  let S := T.product T
  let Q := S.filter (fun z => w z.1=w z.2 ∧ z.1 0 < D*(radius z+1)^3 ∧ different z ∧ ¬old z)
  let U := S.filter (fun z => w z.1=w z.2 ∧ rel z)
  let V := S.filter (fun z => w z.1=w z.2 ∧ z.1 0 < D*(radius z+1)^3 ∧ different z ∧ ¬rel z)
  have hR : R=Q := rfl
  have hU : (U.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := h M hM A hA
  have hV : (V.card : ℝ) ≤ K*(M : ℝ)^ε*(A.card : ℝ)^5 := h' M hM A hA
  have hcover : Q ⊆ U ∪ V := by
    intro z hz
    obtain ⟨hm,he,hr,hd,_⟩ := mem_filter.mp hz
    by_cases hn : rel z
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,he,hn⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,he,hr,hd,hn⟩))
  have hcount : Q.card ≤ U.card+V.card :=
    (card_le_card hcover).trans (card_union_le _ _)
  rw [hR]
  calc
    _ ≤ (U.card : ℝ)+(V.card : ℝ) := by exact_mod_cast hcount
    _ ≤ _ := add_le_add hU hV
    _ = _ := by ring