import GBLinnikMajorAnalyticCompletionGrowth

open Complex DirichletCharacter
namespace GBLinnikMajorAnalyticCompletionOrder
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionGrowth GBLinnikMajorAnalyticDirichletStrip

theorem completion_fe {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) :
    completion χ (1-s) = χ.rootNumber * completion χ⁻¹ s := by
  unfold completion
  rw [hp.completedLFunction_one_sub]
  have hQ : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have he : (q:ℂ)^((1-s)/2) * (q:ℂ)^(s-1/2) = (q:ℂ)^(s/2) := by
    rw [← cpow_add _ _ hQ]
    congr 1
    ring
  calc
    _ = ((q:ℂ)^((1-s)/2) * (q:ℂ)^(s-1/2)) *
        χ.rootNumber * (χ⁻¹).completedLFunction s := by ring
    _ = _ := by rw [he]; ring

theorem shape_mono {q X Y : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    Real.exp (X*(Real.log X+Real.log q)) ≤ Real.exp (Y*(Real.log Y+Real.log q)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul hXY
    (add_le_add_left (Real.log_le_log (by linarith) hXY) _)
    (add_nonneg (Real.log_nonneg hX) (Real.log_nonneg hq)) (by linarith)

theorem completion_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      ‖completion χ s‖ ≤ C *
        Real.exp ((‖s‖+2) * (Real.log (‖s‖+2)+Real.log q)) := by
  obtain ⟨C₀,hC₀,hR⟩ := completion_right χ
  obtain ⟨C₁,hC₁,hS⟩ := completion_strip χ hχ (-1) 2
  obtain ⟨C₂,hC₂,hL⟩ := completion_right χ⁻¹
  let C := C₀+C₁+‖χ.rootNumber‖*C₂
  have hroot : 0 ≤ ‖χ.rootNumber‖*C₂ := mul_nonneg (norm_nonneg _) hC₂
  have hC : 0 ≤ C := by dsimp [C]; linarith only [hC₀,hC₁,hroot]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨C,hC,?_⟩
  intro s
  let X := ‖s‖+2
  let E := Real.exp (X*(Real.log X+Real.log q))
  have hX : 1 ≤ X := by unfold X; linarith [norm_nonneg s]
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr
    (mul_nonneg (by linarith) (add_nonneg (Real.log_nonneg hX) (Real.log_nonneg hq)))
  change ‖completion χ s‖ ≤ C*E
  by_cases hsr : 2 ≤ s.re
  · have hh : Real.exp ((‖s‖+1)*(Real.log (‖s‖+1)+Real.log q)) ≤ E := by
      apply shape_mono hq (by linarith [norm_nonneg s])
      unfold X
      linarith
    exact (hR s hsr).trans (mul_le_mul (by dsimp [C]; linarith only [hC₁,hroot]) hh
      (Real.exp_pos _).le hC)
  · by_cases hsl : -1 ≤ s.re
    · exact (hS s hsl (le_of_not_ge hsr)).trans (by
        calc
          C₁ ≤ C := by dsimp [C]; linarith only [hC₀,hroot]
          _ ≤ C*E := le_mul_of_one_le_right hC hE)
    · have hsr' : 2 ≤ (1-s).re := by
        rw [sub_re,one_re]
        linarith [lt_of_not_ge hsl]
      have he := completion_fe χ hp (1-s)
      rw [sub_sub_cancel] at he
      rw [he,norm_mul]
      have hN : ‖1-s‖+1 ≤ X := by
        have hh := norm_sub_le (1:ℂ) s
        rw [norm_one] at hh
        unfold X
        linarith
      have hh : Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q)) ≤ E :=
        shape_mono hq (by linarith [norm_nonneg ((1:ℂ)-s)]) hN
      calc
        _ ≤ ‖χ.rootNumber‖ * (C₂*Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q))) :=
          mul_le_mul_of_nonneg_left (hL (1-s) hsr') (norm_nonneg _)
        _ = (‖χ.rootNumber‖*C₂) * Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q)) := by ring
        _ ≤ _ := mul_le_mul (by unfold C; linarith) hh (Real.exp_pos _).le hC

theorem order_bound_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {p : ℝ} (hp₀ : 1 < p) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ,
      ‖completion χ s‖ ≤ C * Real.exp (A*(‖s‖+2)^p) := by
  obtain ⟨C,hC,hB⟩ := completion_global χ hχ hp
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let A := 1/(p-1)+Real.log q
  have hA : 0 ≤ A := by
    unfold A
    exact add_nonneg (one_div_nonneg.mpr (by linarith)) (Real.log_nonneg hq)
  refine ⟨C,A,hC,hA,?_⟩
  intro s
  let X := ‖s‖+2
  have hX : 1 ≤ X := by unfold X; linarith [norm_nonneg s]
  apply (hB s).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  change X*(Real.log X+Real.log q) ≤ A*X^p
  have h₀ := Real.log_le_rpow_div (by linarith : 0 ≤ X) (show 0 < p-1 by linarith)
  have h₁ : 1 ≤ X^(p-1) := by
    calc
      1 = X^(0:ℝ) := (Real.rpow_zero X).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hl := mul_le_mul_of_nonneg_left h₁ (Real.log_nonneg hq)
  have he : X^p = X * X^(p-1) := by
    calc
      _ = X^((1:ℝ)+(p-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by linarith : 0 < X), Real.rpow_one]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₀ hl) (show 0 ≤ X by linarith)
  simp only [mul_one] at hh
  refine hh.trans_eq ?_
  unfold A
  ring

/-- Generic order-one input with no shifted radii or prefactors. -/
theorem order_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {p : ℝ} (hp₀ : 1 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖completion χ s‖ ≤ Real.exp (A*‖s‖^p) := by
  obtain ⟨C,B,hC,hB,h⟩ := order_bound_shift χ hχ hp hp₀
  refine ⟨C+B*3^p,by positivity,?_⟩
  intro s hs
  have hS : ‖s‖+2 ≤ 3*‖s‖ := by linarith
  have hP : (‖s‖+2)^p ≤ (3:ℝ)^p*‖s‖^p := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (norm_nonneg s)]
    exact Real.rpow_le_rpow (by positivity) hS (by linarith)
  have hS₁ : 1 ≤ ‖s‖^p := by
    calc
      _ = ‖s‖^(0:ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hC₁ : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  apply (h s).trans
  refine (mul_le_mul hC₁ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hP hB))
    (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hS₁ hC
  rw [mul_one] at hh
  linarith only [hh]

end GBLinnikMajorAnalyticCompletionOrder
#print axioms GBLinnikMajorAnalyticCompletionOrder.completion_global
#print axioms GBLinnikMajorAnalyticCompletionOrder.order_bound_shift

#print axioms GBLinnikMajorAnalyticCompletionOrder.order_bound
