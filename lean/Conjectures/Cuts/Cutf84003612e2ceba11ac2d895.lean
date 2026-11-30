import Mathlib
import Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33

open scoped BigOperators

-- child 1 zh: 前两阶幂和分别相等的全部四次多项式碰撞，具有支撑大小四次方的统一上界，允许重复端点。
-- child 1 en: Bound all quartic collisions with matching first and second power sums by the fourth power of the support size, including repeated endpoints.
-- child 2 zh: 控制前两阶幂和至少一项不相等的剩余四次碰撞，常数须独立于尺度和支撑。
-- child 2 en: Bound the remaining quartic collisions with a mismatch in the first or second power sum, uniformly in scale and support.
theorem Conjectures.Cuts.Cutf84003612e2ceba11ac2d895
    (balanced : ∀ (P : Polynomial ℤ), P.natDegree=4 → ∀ ε : ℝ, 0<ε →
  ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A);
  (((Q.product Q).filter (fun z => ((∑ i : Fin 4, (z.1 i : ℤ))=(∑ i : Fin 4, (z.2 i : ℤ)) ∧ (∑ i : Fin 4, (z.1 i : ℤ)^2)=(∑ i : Fin 4, (z.2 i : ℤ)^2)) ∧ (∑ i : Fin 4, P.eval (z.1 i : ℤ))=(∑ i : Fin 4, P.eval (z.2 i : ℤ)))).card : ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4)
    (remainder : ∀ (P : Polynomial ℤ), P.natDegree=4 → ∀ ε : ℝ, 0<ε →
  ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, 2≤M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A);
  (((Q.product Q).filter (fun z => ¬((∑ i : Fin 4, (z.1 i : ℤ))=(∑ i : Fin 4, (z.2 i : ℤ)) ∧ (∑ i : Fin 4, (z.1 i : ℤ)^2)=(∑ i : Fin 4, (z.2 i : ℤ)^2)) ∧ (∑ i : Fin 4, P.eval (z.1 i : ℤ))=(∑ i : Fin 4, P.eval (z.2 i : ℤ)))).card : ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4) :
∀ (x1 : Polynomial ℤ),   x1.natDegree = (4 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   (¬∃ (x10 : ℕ) (x11 : ℕ), (32 : ℕ) * ((x1.coeff (1 : ℕ)).natAbs + (x1.coeff (2 : ℕ)).natAbs + (x1.coeff (3 : ℕ)).natAbs + (x1.coeff (4 : ℕ)).natAbs + (1 : ℕ)) * (x11 + (1 : ℕ)) ^ (4 : ℕ) ≤ x10 ∧ x8 ⊆ Finset.Icc x10 (x10 + x11)) →                     have x11 : ℝ → ℂ := fun (x11 : ℝ) => ∑ x12 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x12) x1) * ↑x11);                     ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x11 x12‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,hbalanced⟩ := balanced P hP ε hε
  obtain ⟨D,hD,hremainder⟩ := remainder P hP ε hε
  refine ⟨C+D,by positivity,?_⟩
  intro M hM A hA _hnot
  dsimp only
  let Q : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ => A)
  let F : (Fin 4 → ℕ) → ℤ := fun a => ∑ i, P.eval (a i:ℤ)
  let momentMatch : ((Fin 4 → ℕ) × (Fin 4 → ℕ)) → Prop := fun z =>
    ((∑ i, (z.1 i:ℤ))=(∑ i, (z.2 i:ℤ)) ∧ (∑ i, (z.1 i:ℤ)^2)=(∑ i, (z.2 i:ℤ)^2))
  let E := (Q.product Q).filter (fun z => F z.1=F z.2)
  let B := (Q.product Q).filter (fun z => momentMatch z ∧ F z.1=F z.2)
  let R := (Q.product Q).filter (fun z => ¬momentMatch z ∧ F z.1=F z.2)
  have hs : E ⊆ B ∪ R := by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    by_cases hm : momentMatch z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,hm,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,hm,he⟩)
  have hc : (E.card:ℝ) ≤ (B.card:ℝ)+(R.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hb : (B.card:ℝ) ≤ C*(M:ℝ)^ε*(A.card:ℝ)^4 := hbalanced M hM A hA
  have hr : (R.card:ℝ) ≤ D*(M:ℝ)^ε*(A.card:ℝ)^4 := hremainder M hM A hA
  rw [Conjectures.Cuts.Task4258c8db4b0e59f69cc4fa33 (fun n => P.eval (n:ℤ)) A]
  change (E.card:ℝ) ≤ _
  nlinarith only [hc,hb,hr]
