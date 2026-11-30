import Mathlib

open scoped BigOperators

-- child 1 zh: 对乘积不变量相等的全部四次多项式碰撞证明统一支撑四次方界，允许任意矩差和重复端点。
-- child 1 en: Bound all quartic collisions with equal complementary affine-factor products, allowing arbitrary moment gaps and repeated endpoints.
-- child 2 zh: 对乘积不变量不相等的剩余四次多项式碰撞证明统一支撑四次方界。
-- child 2 en: Bound the remaining quartic collisions with unequal complementary affine-factor products.
theorem Conjectures.Cuts.Cut6ad5b7344219b8e2ae201921
    (same_product : ∀ (P : Polynomial ℤ), P.natDegree=4 → ∀ ε : ℝ, 0<ε →
  ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A);
  let I : (Fin 4 → ℕ) → ℤ := fun a => ∏ i, (4*P.coeff 4*(∑ j, (a j:ℤ))+3*P.coeff 3-4*P.coeff 4*(a i:ℤ));
  (((Q.product Q).filter (fun z => (∑ i : Fin 4, P.eval (z.1 i:ℤ))=(∑ i : Fin 4, P.eval (z.2 i:ℤ)) ∧ I z.1=I z.2)).card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4)
    (different_product : ∀ (P : Polynomial ℤ), P.natDegree=4 → ∀ ε : ℝ, 0<ε →
  ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A);
  let I : (Fin 4 → ℕ) → ℤ := fun a => ∏ i, (4*P.coeff 4*(∑ j, (a j:ℤ))+3*P.coeff 3-4*P.coeff 4*(a i:ℤ));
  (((Q.product Q).filter (fun z => (∑ i : Fin 4, P.eval (z.1 i:ℤ))=(∑ i : Fin 4, P.eval (z.2 i:ℤ)) ∧ I z.1≠I z.2)).card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4) :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   (↑{x11 ∈ x10.product x10 | ¬(∑ x12 : Fin (4 : ℕ), (↑(x11.1 x12) : ℤ) = ∑ x12 : Fin (4 : ℕ), (↑(x11.2 x12) : ℤ) ∧ ∑ x12 : Fin (4 : ℕ), (↑(x11.1 x12) : ℤ) ^ (2 : ℕ) = ∑ x12 : Fin (4 : ℕ), (↑(x11.2 x12) : ℤ) ^ (2 : ℕ)) ∧ ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,hsame⟩ := same_product P hP ε hε
  obtain ⟨D,hD,hdifferent⟩ := different_product P hP ε hε
  refine ⟨C+D,by positivity,?_⟩
  intro M hM A hA
  dsimp only
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A)
  let F : (Fin 4 → ℕ) → ℤ := fun a => ∑ i, P.eval (a i:ℤ)
  let I : (Fin 4 → ℕ) → ℤ := fun a => ∏ i, (4*P.coeff 4*(∑ j, (a j:ℤ))+3*P.coeff 3-4*P.coeff 4*(a i:ℤ))
  let momentMatch : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Prop := fun z =>
    ((∑ i, (z.1 i:ℤ))=(∑ i, (z.2 i:ℤ)) ∧ (∑ i, (z.1 i:ℤ)^2)=(∑ i, (z.2 i:ℤ)^2))
  let E := (Q.product Q).filter (fun z => ¬momentMatch z ∧ F z.1=F z.2)
  let B := (Q.product Q).filter (fun z => F z.1=F z.2 ∧ I z.1=I z.2)
  let R := (Q.product Q).filter (fun z => F z.1=F z.2 ∧ I z.1≠I z.2)
  have hs : E ⊆ B ∪ R := by
    intro z hz
    obtain ⟨hz,_,he⟩:=Finset.mem_filter.mp hz
    by_cases hi : I z.1=I z.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,he,hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,he,hi⟩)
  have hc : (E.card:ℝ) ≤ (B.card:ℝ)+(R.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hb : (B.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := hsame M hM A hA
  have hr : (R.card:ℝ) ≤ D*(M:ℝ)^ε*(A.card:ℝ)^4 := hdifferent M hM A hA
  change (E.card:ℝ) ≤ _
  nlinarith only [hc,hb,hr]
