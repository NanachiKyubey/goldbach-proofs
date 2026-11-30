import Mathlib

open Classical in
theorem Conjectures.Cuts.Task399bc2351dbb7a67de90eee5 :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 : ℕ) (x3 : Finset ℕ) (x4 : Fin x2 → ℕ) (x5 : Finset ℕ),   have x6 : Finset (Fin x2 → ℕ) := Fintype.piFinset fun (x6 : Fin x2) => x3;   ‖∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x8 : Fin x2, ∑ x9 ∈ x3, x1 (x9 * x4 x8) x7) * Star.star (∑ x8 ∈ x5, x1 x8 x7)‖ = ↑{x7 ∈ x6 | ∑ x8 : Fin x2, x7 x8 * x4 x8 ∈ x5}.card) := by
  change (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x10 : ℕ) (x4 : Finset ℕ) (x11 : Fin x10 → ℕ) (x12 : Finset ℕ), have x13 : Finset (Fin x10 → ℕ) := Fintype.piFinset (fun (_ : Fin x10) => x4); ‖∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x16 : Fin x10, ∑ x17 ∈ x4, x1 (x17 * x11 x16) x15) * Star.star (∑ x16 ∈ x12, x1 x16 x15)‖ = (↑({f ∈ x13 | (∑ x16 : Fin x10, f x16 * x11 x16) ∈ x12}.card) : ℝ))
  classical
  intro x1 k A w E
  let Box : Finset (Fin k → ℕ) := Fintype.piFinset (fun (_ : Fin k) => A)
  let val : (Fin k → ℕ) → ℕ := fun f => ∑ i : Fin k, f i * w i
  change ‖∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ i : Fin k, ∑ d ∈ A, x1 (d * w i) t) * Star.star (∑ n ∈ E, x1 n t)‖ =
    (↑({f ∈ Box | val f ∈ E}.card) : ℝ)
  let eZ : ℤ → ℝ → ℂ := fun m t =>
    Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑m : ℂ) * (↑t : ℂ))
  have hx1_real : ∀ (n : ℕ) (t : ℝ),
      x1 n t = Complex.exp ((↑((2 : ℝ) * Real.pi * (↑n : ℝ) * t) : ℂ) * Complex.I) := by
    intro n t
    dsimp only [x1]
    congr 1
    push_cast
    ring
  have hx1_prod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ) (t : ℝ),
      (∏ i ∈ s, x1 (g i) t) = x1 (∑ i ∈ s, g i) t := by
    intro ι _ s g t
    induction s using Finset.induction_on with
    | empty => simp [x1]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      dsimp only [x1]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have hx1_mul_star : ∀ (a m : ℕ) (t : ℝ),
      x1 a t * Star.star (x1 m t) = eZ ((a : ℤ) - (m : ℤ)) t := by
    intro a m t
    rw [hx1_real a t, hx1_real m t, Complex.star_def, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    dsimp only [eZ]
    congr 1
    push_cast
    ring
  have heZ_cont : ∀ (m : ℤ), Continuous (eZ m) := by
    intro m
    dsimp only [eZ]
    fun_prop
  have hint_eZ : ∀ (m : ℤ), (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), eZ m t) = if m = 0 then 1 else 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm
      simp [eZ]
    · let c : ℂ := (m : ℂ) * ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I)
      have heq : ∀ t : ℝ, eZ m t = Complex.exp (c * (↑t : ℂ)) := by
        intro t
        dsimp only [eZ, c]
        congr 1
        ring
      have hc : c ≠ 0 := by
        dsimp only [c]
        exact mul_ne_zero (Int.cast_ne_zero.mpr hm)
          (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      simp_rw [heq]
      rw [integral_exp_mul_complex hc]
      simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]
  have hpoint : ∀ (t : ℝ),
      (∏ i : Fin k, ∑ d ∈ A, x1 (d * w i) t) * Star.star (∑ n ∈ E, x1 n t) =
      ∑ f ∈ Box, ∑ n ∈ E, eZ ((val f : ℤ) - (n : ℤ)) t := by
    intro t
    have hp : (∏ i : Fin k, ∑ d ∈ A, x1 (d * w i) t) =
        ∑ f ∈ Box, x1 (val f) t := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact hx1_prod Finset.univ (fun i : Fin k => f i * w i) t
    rw [hp, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact hx1_mul_star (val f) n t
  have hint_eq :
      (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ),
        (∏ i : Fin k, ∑ d ∈ A, x1 (d * w i) t) * Star.star (∑ n ∈ E, x1 n t)) =
      (↑({f ∈ Box | val f ∈ E}.card) : ℂ) := by
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun f _ =>
      (continuous_finsetSum E (fun n _ => heZ_cont ((val f : ℤ) - (n : ℤ)))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (heZ_cont _).intervalIntegrable _ _)]
    simp_rw [hint_eZ]
    have hsub_zero : ∀ (u v : ℕ), ((u : ℤ) - (v : ℤ) = 0) ↔ u = v := by
      intro u v
      omega
    simp_rw [hsub_zero]
    have hinner : ∀ f : Fin k → ℕ,
        (∑ n ∈ E, (if val f = n then (1 : ℂ) else 0)) = if val f ∈ E then (1 : ℂ) else 0 := by
      intro f
      exact Finset.sum_ite_eq E (val f) (fun _ => (1 : ℂ))
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hint_eq]
  exact Complex.norm_natCast _
