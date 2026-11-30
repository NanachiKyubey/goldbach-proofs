import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith.Frontend

theorem Conjectures.Cuts.Cut03dccbf3c55b28b939a40354
    (repeated :
      ∀ (P : Polynomial ℤ), 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
          let U : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => A
          let V : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
          let E : (Fin 4 → ℕ) → ℤ := fun x => ∑ i, P.eval (x i : ℤ)
          let D : (Fin 3 → ℕ) → (Fin 4 → ℕ) := fun t => ![t 0, t 0, t 1, t 2]
          let R := (U.product V).filter fun z =>
            2 * P.eval (z.1 0 : ℤ) + P.eval (z.1 1 : ℤ) + P.eval (z.1 2 : ℤ) = E z.2 ∧
              ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ D z.1 ∘ σ
          (R.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if P.natDegree = 3 then (5 : ℕ) else 4))
    (injectivePair :
      ∀ (P : Polynomial ℤ), 3 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
          let V : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
          let E : (Fin 4 → ℕ) → ℤ := fun x => ∑ i, P.eval (x i : ℤ)
          let O := (V.product V).filter fun z => E z.1 = E z.2 ∧ ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ z.1 ∘ σ
          let J := (O.filter fun z => Function.Injective z.1).filter fun z => Function.Injective z.2
          (J.card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ (if P.natDegree = 3 then (5 : ℕ) else 4)) :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   have x11 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x11 : Fin (4 : ℕ) → ℕ) => ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11 x12)) x1;                   ↑{x12 ∈ x10.product x10 | x11 x12.1 = x11 x12.2 ∧ ∀ (x13 : Equiv.Perm (Fin (4 : ℕ))), x12.2 ≠ x12.1 ∘ ⇑x13}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  classical
  have bridge (P : Polynomial ℤ) (A : Finset ℕ) :
      let U : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => A
      let V : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
      let E : (Fin 4 → ℕ) → ℤ := fun x => ∑ i, P.eval (x i : ℤ)
      let D : (Fin 3 → ℕ) → (Fin 4 → ℕ) := fun t => ![t 0, t 0, t 1, t 2]
      let O := (V.product V).filter fun z => E z.1 = E z.2 ∧ ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ z.1 ∘ σ
      let R := (U.product V).filter fun z =>
        2 * P.eval (z.1 0 : ℤ) + P.eval (z.1 1 : ℤ) + P.eval (z.1 2 : ℤ) = E z.2 ∧
          ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ D z.1 ∘ σ
      let J := (O.filter fun z => Function.Injective z.1).filter fun z => Function.Injective z.2
      O.card ≤ 12 * R.card + J.card := by
    classical
    intro U V E D O R J
    let K := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun ij => ij.1 < ij.2
    let rot (ij : Fin 4 × Fin 4) : Equiv.Perm (Fin 4) :=
      let s := Equiv.swap 0 ij.1
      (Equiv.swap 1 (s ij.2)).trans s
    have six : K.card = 6 := by decide +kernel
    have positions : ∀ ij ∈ K, rot ij 0 = ij.1 ∧ rot ij 1 = ij.2 := by decide +kernel
    let F := O.filter fun z => Function.Injective z.1
    let L := O.filter fun z => ¬Function.Injective z.1
    let T := F.filter fun z => ¬Function.Injective z.2
    have part₁ : F.card + L.card = O.card := Finset.card_filter_add_card_filter_not _
    have part₂ : J.card + T.card = F.card := Finset.card_filter_add_card_filter_not _
    have energy (x : Fin 4 → ℕ) (s : Equiv.Perm (Fin 4)) : E (x ∘ s) = E x :=
      Equiv.sum_comp s (fun i => P.eval (x i : ℤ))
    have doubleEnergy (t : Fin 3 → ℕ) :
        E (D t) = 2 * P.eval (t 0 : ℤ) + P.eval (t 1 : ℤ) + P.eval (t 2 : ℤ) := by
      simp [E, D, Fin.sum_univ_succ]
      ring
    let pack (x : Fin 4 → ℕ) : Fin 3 → ℕ := ![x 0, x 2, x 3]
    have fill (u : Fin 4 → ℕ) (hu : u 0 = u 1) : D (pack u) = u := by
      funext i
      fin_cases i <;> first | rfl | exact hu
    let emit (w : (Fin 4 × Fin 4) × ((Fin 3 → ℕ) × (Fin 4 → ℕ))) :=
      (D w.2.1 ∘ (rot w.1).symm, w.2.2)
    have cover : L ⊆ (K.product R).image emit := by
      rintro ⟨x,y⟩ hz
      obtain ⟨ho, hn⟩ := Finset.mem_filter.mp hz
      obtain ⟨hm, eqS, non⟩ := Finset.mem_filter.mp ho
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
      have pair : ∃ i j : Fin 4, i < j ∧ x i = x j := by
        by_contra nope
        apply hn
        intro i j hij
        rcases lt_trichotomy i j with h | h | h
        · exact False.elim (nope ⟨i,j,h,hij⟩)
        · exact h
        · exact False.elim (nope ⟨j,i,h,hij.symm⟩)
      obtain ⟨i,j,hij,hxij⟩ := pair
      have hk : (i,j) ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      let s := rot (i,j)
      let t := pack (x ∘ s)
      have pos := positions (i,j) hk
      have hD : D t = x ∘ s := fill (x ∘ s) (by change x (rot (i,j) 0) = x (rot (i,j) 1); rw [pos.1,pos.2]; exact hxij)
      have hxA : ∀ a, x a ∈ A := Fintype.mem_piFinset.mp hx
      have ht : t ∈ U := Fintype.mem_piFinset.mpr (by intro a; fin_cases a <;> apply hxA)
      have hr : (t,y) ∈ R := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht,hy⟩, ?_, ?_⟩
        · exact (doubleEnergy t).symm.trans ((congrArg E hD).trans ((energy x s).trans eqS))
        · intro p he
          apply non (p.trans s)
          change y = D t ∘ p at he
          rw [hD] at he
          exact he
      refine Finset.mem_image.mpr ⟨((i,j),(t,y)), Finset.mem_product.mpr ⟨hk,hr⟩, ?_⟩
      change (D t ∘ s.symm, y) = (x, y)
      refine congrArg (fun f : Fin 4 → ℕ => (f, y)) ?_
      funext a
      change D t (s.symm a) = x a
      rw [hD]
      exact congrArg x (s.apply_symm_apply a)
    have lb : L.card ≤ 6 * R.card := calc
      L.card ≤ ((K.product R).image emit).card := Finset.card_le_card cover
      _ ≤ (K.product R).card := Finset.card_image_le
      _ = 6 * R.card := by rw [Finset.product_eq_sprod, Finset.card_product, six]
    have swapped : T ⊆ L.image Prod.swap := by
      rintro ⟨x,y⟩ hz
      obtain ⟨hf,hy⟩ := Finset.mem_filter.mp hz
      obtain ⟨ho,_⟩ := Finset.mem_filter.mp hf
      obtain ⟨hm,eqS,non⟩ := Finset.mem_filter.mp ho
      obtain ⟨hxV,hyV⟩ := Finset.mem_product.mp hm
      refine Finset.mem_image.mpr ⟨(y,x), Finset.mem_filter.mpr ⟨?_,hy⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyV,hxV⟩, eqS.symm, ?_⟩
      intro p he
      apply non p.symm
      funext a
      have hh := congrFun he (p.symm a)
      simpa [Function.comp_def] using hh.symm
    have rb : T.card ≤ L.card := (Finset.card_le_card swapped).trans Finset.card_image_le
    omega
  intro P hP ε hε
  obtain ⟨cR, hRpos, rBound⟩ := repeated P hP ε hε
  obtain ⟨cJ, hJpos, jBound⟩ := injectivePair P hP ε hε
  refine ⟨12 * cR + cJ, by positivity, ?_⟩
  intro M hM A hA
  let U : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => A
  let V : Finset (Fin 4 → ℕ) := Fintype.piFinset fun _ => A
  let E : (Fin 4 → ℕ) → ℤ := fun x => ∑ i, P.eval (x i : ℤ)
  let D : (Fin 3 → ℕ) → (Fin 4 → ℕ) := fun t => ![t 0, t 0, t 1, t 2]
  let O := (V.product V).filter fun z => E z.1 = E z.2 ∧ ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ z.1 ∘ σ
  let R := (U.product V).filter fun z =>
    2 * P.eval (z.1 0 : ℤ) + P.eval (z.1 1 : ℤ) + P.eval (z.1 2 : ℤ) = E z.2 ∧
      ∀ σ : Equiv.Perm (Fin 4), z.2 ≠ D z.1 ∘ σ
  let J := (O.filter fun z => Function.Injective z.1).filter fun z => Function.Injective z.2
  let u : ℝ := (M : ℝ) ^ ε
  let v : ℝ := (A.card : ℝ) ^ (if P.natDegree = 3 then (5 : ℕ) else 4)
  have hr : (R.card : ℝ) ≤ cR * u * v := rBound M hM A hA
  have hj : (J.card : ℝ) ≤ cJ * u * v := jBound M hM A hA
  have hnat : O.card ≤ 12 * R.card + J.card := bridge P A
  have ho : (O.card : ℝ) ≤ 12 * (R.card : ℝ) + (J.card : ℝ) := by exact_mod_cast hnat
  change (O.card : ℝ) ≤ (12 * cR + cJ) * u * v
  calc
    (O.card : ℝ) ≤ 12 * (R.card : ℝ) + (J.card : ℝ) := ho
    _ ≤ 12 * (cR * u * v) + cJ * u * v := add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num)) hj
    _ = (12 * cR + cJ) * u * v := by ring
