import Mathlib

open Finset

-- child 1 en: Bound cubic collisions having a nonzero relation with coefficients in minus one, zero, or one on at most six selected entries.
-- child 1 zh: 估计在至多六个坐标上存在非零正负一线性关系的三次多项式碰撞。
-- child 2 en: Bound the far nonpermutation collisions that have no such relation on six entries.
-- child 2 zh: 估计没有上述六坐标关系的远距非重排碰撞。
theorem Conjectures.Cuts.Cut34fe8a35b6d95458b17167c6
    (hRelation : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let T := Fintype.piFinset (fun _ : Fin 4 => A)
      let w (x : Fin 4 → ℕ) := ∑ i, P.eval (x i : ℤ)
      let rel (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
        ∃ e : Fin 6 → Fin 8, ∃ c : Fin 6 → Fin 3,
          (∀ i j, e i = e j → i = j) ∧ (∃ i, c i ≠ 1) ∧
          (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 (e i) : ℕ) : ℤ)) = 0
      ((((T.product T).filter (fun z => w z.1=w z.2 ∧ rel z)).card : ℝ)) ≤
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
        ∃ e : Fin 6 → Fin 8, ∃ c : Fin 6 → Fin 3,
          (∀ i j, e i = e j → i = j) ∧ (∃ i, c i ≠ 1) ∧
          (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 (e i) : ℕ) : ℤ)) = 0
      let R := (T.product T).filter (fun z => w z.1=w z.2 ∧
        z.1 0 < D*((Finset.univ : Finset (Fin 4)).sup (fun i =>
          max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))+1)^3 ∧
        (¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i = z.1 (e i)) ∧ ¬rel z)
      (R.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ := ((8 : ℕ) * (∑ x10 ∈ Finset.range (4 : ℕ), ∑ x11 ∈ Finset.range (4 : ℕ), ((↑((x10 + x11).choose x10) : ℤ) * (x1.coeff : ℕ → ℤ) (x10 + x11)).natAbs + (1 : ℕ)) + (1 : ℕ)) * (8 : ℕ) + (1 : ℕ);                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13) : ℤ) x1;                   have x13 : ℕ := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ x13.1 (0 : Fin (4 : ℕ)) < x10 * ((Finset.univ.sup fun (x14 : Fin (4 : ℕ)) => Max.max ((x13.1 (0 : Fin (4 : ℕ))).dist (x13.1 x14)) ((x13.1 (0 : Fin (4 : ℕ))).dist (x13.2 x14))) + (1 : ℕ)) ^ (3 : ℕ) ∧ ¬∃ (x14 : Equiv.Perm (Fin (4 : ℕ))), ∀ (x15 : Fin (4 : ℕ)), x13.2 x15 = x13.1 ((x14 : Fin (4 : ℕ) → Fin (4 : ℕ)) x15)}.card;                   (↑x13 : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,h⟩ := hRelation P hP ε hε
  obtain ⟨K,hK,h'⟩ := hResidual P hP ε hε
  refine ⟨C+K,by positivity,?_⟩
  intro M hM A hA D T w F
  let radius (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    (univ : Finset (Fin 4)).sup (fun i =>
      max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))
  let different (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
    ¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i=z.1 (e i)
  let rel (z : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Prop :=
    ∃ e : Fin 6 → Fin 8, ∃ c : Fin 6 → Fin 3,
      (∀ i j, e i = e j → i = j) ∧ (∃ i, c i ≠ 1) ∧
      (∑ i, (((c i).val : ℤ)-1) * ((Fin.append z.1 z.2 (e i) : ℕ) : ℤ)) = 0
  let S := T.product T
  let Q := S.filter (fun z => w z.1=w z.2 ∧ z.1 0 < D*(radius z+1)^3 ∧ different z)
  let U := S.filter (fun z => w z.1=w z.2 ∧ rel z)
  let V := S.filter (fun z => w z.1=w z.2 ∧ z.1 0 < D*(radius z+1)^3 ∧ different z ∧ ¬rel z)
  have hF : F=Q.card := rfl
  have hU : (U.card : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 := h M hM A hA
  have hV : (V.card : ℝ) ≤ K*(M : ℝ)^ε*(A.card : ℝ)^5 := h' M hM A hA
  have hcover : Q ⊆ U ∪ V := by
    intro z hz
    obtain ⟨hm,he,hr,hd⟩ := mem_filter.mp hz
    by_cases hn : rel z
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,he,hn⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,he,hr,hd,hn⟩))
  have hcount : Q.card ≤ U.card+V.card :=
    (card_le_card hcover).trans (card_union_le _ _)
  rw [hF]
  calc
    _ ≤ (U.card : ℝ)+(V.card : ℝ) := by exact_mod_cast hcount
    _ ≤ _ := add_le_add hU hV
    _ = _ := by ring
