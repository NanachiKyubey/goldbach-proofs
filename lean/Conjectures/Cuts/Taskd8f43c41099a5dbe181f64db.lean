import Mathlib

open scoped BigOperators

namespace SquareStress

abbrev Vertex := Fin 17
abbrev Point := ℝ × ℝ
abbrev Edge := { e : Vertex × Vertex // e.1 < e.2 }
abbrev Space := Vertex → Point

theorem weights_of_no_separator (V : Edge → Space)
    (hno : ¬ ∃ f : StrongDual ℝ Space, ∀ e, 0 < f (V e)) :
    ∃ w : Edge → ℝ, (∀ e, 0 ≤ w e) ∧ ∑ e, w e = 1 ∧ ∑ e, w e • V e = 0 := by
  classical
  have hmem : (0 : Space) ∈ convexHull ℝ (Set.range V) := by
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (Set.range V))
      ((Set.finite_range V).isClosed_convexHull ℝ) hn
    apply hno
    refine ⟨f, fun e => ?_⟩
    have he := hf (V e) (subset_convexHull ℝ (Set.range V) ⟨e, rfl⟩)
    have hu' : 0 < u := by simpa only [map_zero] using hu
    exact hu'.trans he
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨s, w, hw, hsum, hzero⟩ := hmem
  rw [Finset.affineCombination_eq_linear_combination s V w hsum] at hzero
  let w' : Edge → ℝ := fun e => if e ∈ s then w e else 0
  refine ⟨w', ?_, ?_, ?_⟩
  · intro e
    dsimp [w']
    split_ifs with he
    · exact hw e he
    · exact le_rfl
  · simpa [w', ← Finset.sum_filter] using hsum
  · simpa [w', ite_smul, ← Finset.sum_filter] using hzero

theorem single_eval (f : StrongDual ℝ Space) (i : Vertex) (z : Point) :
    f (Pi.single i z) = z.1 * f (Pi.single i (1, 0)) + z.2 * f (Pi.single i (0, 1)) := by
  have h : Pi.single i z =
      z.1 • (Pi.single i (1, 0) : Space) + z.2 • (Pi.single i (0, 1) : Space) := by
    funext j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Ne.symm hij]
  rw [h, map_add, map_smul, map_smul]
  rfl

end SquareStress

theorem Conjectures.Cuts.Taskd8f43c41099a5dbe181f64db : (let x1 : Type := Fin (17 : ℕ); let x2 : Type := ℝ × ℝ; let x3 : Type := { x3 : x1 × x1 // x3.1 < x3.2 }; have x4 : x2 → x2 → ℝ := fun (x4 x5 : x2) => x4.1 * x5.1 + x4.2 * x5.2; have x5 : (x3 → ℝ) → (x3 → ℝ) → x1 → ℝ := fun (x5 x6 : x3 → ℝ) (x7 : x1) => (∑ x8 : x3, if (↑x8 : x1 × x1).1 = x7 then x5 x8 * x6 x8 else (0 : ℝ)) - ∑ x8 : x3, if (↑x8 : x1 × x1).2 = x7 then x5 x8 * x6 x8 else (0 : ℝ); have x6 : (x3 → x2) → Prop := fun (x6 : x3 → x2) => ∃ (x7 : x1 → x2), ∀ (x8 : x3), (0 : ℝ) < x4 (x6 x8) (x7 (↑x8 : x1 × x1).2 - x7 (↑x8 : x1 × x1).1); ∀ (x7 : x3 → x2), ¬x6 x7 → ∃ (x9 : x3 → ℝ), (0 : x3 → ℝ) ≤ x9 ∧ ∑ x10 : x3, x9 x10 = (1 : ℝ) ∧ ∀ (x10 : x1), x5 x9 (fun (x11 : x3) => (x7 x11).1) x10 = (0 : ℝ) ∧ x5 x9 (fun (x11 : x3) => (x7 x11).2) x10 = (0 : ℝ)) := by
  classical
  dsimp only
  intro normals hno
  let V : SquareStress.Edge → SquareStress.Space := fun e =>
    Pi.single e.val.2 (normals e) - Pi.single e.val.1 (normals e)
  have hsep : ¬ ∃ f : StrongDual ℝ SquareStress.Space, ∀ e, 0 < f (V e) := by
    rintro ⟨f, hf⟩
    apply hno
    let p : SquareStress.Space := fun i =>
      (f (Pi.single i (1, 0)), f (Pi.single i (0, 1)))
    refine ⟨p, fun e => ?_⟩
    have he := hf e
    dsimp [V] at he
    rw [map_sub, SquareStress.single_eval f e.val.2 (normals e),
      SquareStress.single_eval f e.val.1 (normals e)] at he
    dsimp [p]
    nlinarith [he]
  obtain ⟨w, hw, hsum, hzero⟩ := SquareStress.weights_of_no_separator V hsep
  refine ⟨w, hw, hsum, ?_⟩
  intro i
  have hx := congrArg (fun v : SquareStress.Space => (v i).1) hzero
  have hy := congrArg (fun v : SquareStress.Space => (v i).2) hzero
  have hVx (e : SquareStress.Edge) : (V e i).1 =
      (if e.val.2 = i then (normals e).1 else 0) -
      (if e.val.1 = i then (normals e).1 else 0) := by
    change ((Pi.single e.val.2 (normals e) : SquareStress.Space) i).1 -
      ((Pi.single e.val.1 (normals e) : SquareStress.Space) i).1 = _
    rw [Pi.single_apply, Pi.single_apply]
    simp only [eq_comm]
    split_ifs <;> rfl
  have hVy (e : SquareStress.Edge) : (V e i).2 =
      (if e.val.2 = i then (normals e).2 else 0) -
      (if e.val.1 = i then (normals e).2 else 0) := by
    change ((Pi.single e.val.2 (normals e) : SquareStress.Space) i).2 -
      ((Pi.single e.val.1 (normals e) : SquareStress.Space) i).2 = _
    rw [Pi.single_apply, Pi.single_apply]
    simp only [eq_comm]
    split_ifs <;> rfl
  simp only [Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy
  simp only [hVx, hVy, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib] at hx hy
  change _ = (0 : ℝ) at hx hy
  constructor <;> linarith
