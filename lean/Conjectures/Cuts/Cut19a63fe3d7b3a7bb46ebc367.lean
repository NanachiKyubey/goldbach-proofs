import Mathlib

open Finset

-- child 1 en: The eighth moment is bounded by the far nonpermutation collision count plus a quartic-size error for permutations and local collisions.
-- child 1 zh: 八阶矩至多是远距非重排碰撞数，加上来自重排和局部碰撞的四次规模误差。
-- child 2 en: Bound the remaining far nonpermutation collisions by the required C M^epsilon times the fifth power of the set size.
-- child 2 zh: 对余下的远距非重排碰撞，证明所需的 C M^epsilon 乘集合大小五次方上界。
theorem Conjectures.Cuts.Cut19a63fe3d7b3a7bb46ebc367
    (hNear : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let D := (8*((∑ r ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (((r+j).choose r : ℤ)*P.coeff (r+j)).natAbs)+1)+1)*8+1
      let T := Fintype.piFinset (fun _ : Fin 4 => A)
      let w (x : Fin 4 → ℕ) := ∑ i, P.eval (x i : ℤ)
      let far := ((T.product T).filter (fun z => w z.1=w z.2 ∧
        z.1 0 < D*((Finset.univ : Finset (Fin 4)).sup (fun i =>
          max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))+1)^3 ∧
        ¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i = z.1 (e i))).card
      let f (t : ℝ) := ∑ n ∈ A, Complex.exp ((2 : ℂ)*↑Real.pi*Complex.I*↑(P.eval (n : ℤ))*↑t)
      (∫ t in (0 : ℝ)..1, ‖f t‖^8) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^4+(far : ℝ))
    (hFar : by
    classical
    exact ∀ P : Polynomial ℤ, P.natDegree=3 → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      let D := (8*((∑ r ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (((r+j).choose r : ℤ)*P.coeff (r+j)).natAbs)+1)+1)*8+1
      let T := Fintype.piFinset (fun _ : Fin 4 => A)
      let w (x : Fin 4 → ℕ) := ∑ i, P.eval (x i : ℤ)
      let far := ((T.product T).filter (fun z => w z.1=w z.2 ∧
        z.1 0 < D*((Finset.univ : Finset (Fin 4)).sup (fun i =>
          max (Nat.dist (z.1 0) (z.1 i)) (Nat.dist (z.1 0) (z.2 i)))+1)^3 ∧
        ¬∃ e : Equiv.Perm (Fin 4), ∀ i, z.2 i = z.1 (e i))).card
      (far : ℝ) ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5) :
    (∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 ∈ x8, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑(Polynomial.eval (↑x11) x1) * ↑x10);                   ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x10 x11‖ ^ (8 : ℕ) ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (5 : ℕ)) := by
  classical
  intro P hP ε hε
  obtain ⟨C,hC,h⟩ := hNear P hP ε hε
  obtain ⟨K,hK,h'⟩ := hFar P hP ε hε
  refine ⟨C+K,by positivity,?_⟩
  intro M hM A hA
  have hcard : (A.card : ℝ)^4 ≤ (A.card : ℝ)^5 := by
    by_cases h0 : A.card=0
    · simp [h0]
    · have ha : (1 : ℝ) ≤ A.card := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
      exact pow_le_pow_right₀ ha (by decide)
  have hb : C*(M : ℝ)^ε*(A.card : ℝ)^4 ≤ C*(M : ℝ)^ε*(A.card : ℝ)^5 :=
    mul_le_mul_of_nonneg_left hcard (by positivity)
  calc
    _ ≤ _ := h M hM A hA
    _ ≤ _ := add_le_add hb (h' M hM A hA)
    _ = _ := by ring
