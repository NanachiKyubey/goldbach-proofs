import Mathlib

open Classical in
theorem Conjectures.Cuts.Task31fe9acc26f773926db0e226 :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x1 * ↑x2); ∀ (x2 x3 x4 : ℕ) (x5 : Finset ℕ),   have x6 : Finset (Finset ℕ) := Finset.powersetCard x4 (Finset.range x3);   ‖∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x8 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x9 ∈ Finset.range x3, ((1 : ℂ) + x1 (x2 ^ x9) x7 * x1 (1 : ℕ) x8)) * Star.star (x1 x4 x8)) * Star.star (∑ x8 ∈ x5, x1 x8 x7)‖ = ↑{x7 ∈ x6 | ∑ x8 ∈ x7, x2 ^ x8 ∈ x5}.card) := by
  change (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑x1 : ℂ) * (↑x2 : ℂ)); ∀ (x2 x6 x7 : ℕ) (x10 : Finset ℕ), have x11 : Finset (Finset ℕ) := Finset.powersetCard x7 (Finset.range x6); ‖∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ x14 ∈ Finset.range x6, ((1 : ℂ) + x1 (x2 ^ x14) x12 * x1 (1 : ℕ) x13)) * Star.star (x1 x7 x13)) * Star.star (∑ x13 ∈ x10, x1 x13 x12)‖ = (↑({u ∈ x11 | (∑ x14 ∈ u, x2 ^ x14) ∈ x10}.card) : ℝ))
  classical
  intro x1 b k w E
  let Layer : Finset (Finset ℕ) := Finset.powersetCard w (Finset.range k)
  let val : Finset ℕ → ℕ := fun u => ∑ j ∈ u, b ^ j
  change ‖∫ (t1 : ℝ) in (0 : ℝ)..(1 : ℝ), (∫ (t2 : ℝ) in (0 : ℝ)..(1 : ℝ), (∏ j ∈ Finset.range k, ((1 : ℂ) + x1 (b ^ j) t1 * x1 (1 : ℕ) t2)) * Star.star (x1 w t2)) * Star.star (∑ n ∈ E, x1 n t1)‖ =
    (↑({u ∈ Layer | val u ∈ E}.card) : ℝ)
  let eZ : ℤ → ℝ → ℂ := fun m t =>
    Complex.exp ((2 : ℂ) * (↑Real.pi : ℂ) * Complex.I * (↑m : ℂ) * (↑t : ℂ))
  have hx1_real : ∀ (n : ℕ) (t : ℝ),
      x1 n t = Complex.exp ((↑((2 : ℝ) * Real.pi * (↑n : ℝ) * t) : ℂ) * Complex.I) := by
    intro n t
    dsimp only [x1]
    congr 1
    push_cast
    ring
  have hx1_prod : ∀ (s : Finset ℕ) (g : ℕ → ℕ) (t : ℝ),
      (∏ i ∈ s, x1 (g i) t) = x1 (∑ i ∈ s, g i) t := by
    intro s g t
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
  have hprod_one_add : ∀ (s : Finset ℕ) (g : ℕ → ℂ),
      (∏ j ∈ s, ((1 : ℂ) + g j)) = ∑ u ∈ s.powerset, ∏ j ∈ u, g j := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) := by
        ext u
        simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hu
          by_cases hau : a ∈ u
          · right
            refine ⟨u.erase a, ?_, Finset.insert_erase hau⟩
            intro x hx
            rcases Finset.mem_insert.mp (hu (Finset.mem_of_mem_erase hx)) with rfl | hxs
            · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
            · exact hxs
          · left
            intro x hx
            rcases Finset.mem_insert.mp (hu hx) with rfl | hxs
            · exact False.elim (hau hx)
            · exact hxs
        · rintro (hu | ⟨v, hv, rfl⟩)
          · exact Finset.Subset.trans hu (Finset.subset_insert a s)
          · exact Finset.insert_subset_insert a hv
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu2 with ⟨v, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a v))
      have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
        intro v1 hv1 v2 hv2 heq
        have ha1 : a ∉ v1 := fun h => ha (Finset.mem_powerset.mp hv1 h)
        have ha2 : a ∉ v2 := fun h => ha (Finset.mem_powerset.mp hv2 h)
        have h1 : (insert a v1).erase a = v1 := Finset.erase_insert ha1
        have h2 : (insert a v2).erase a = v2 := Finset.erase_insert ha2
        rw [← h1, ← h2, heq]
      rw [Finset.prod_insert ha, ih, right_distrib, one_mul, Finset.mul_sum, hpow,
        Finset.sum_union hdisj, Finset.sum_image hinj]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
      exact (Finset.prod_insert hav).symm
  have hsub_zero : ∀ (u v : ℕ), ((u : ℤ) - (v : ℤ) = 0) ↔ u = v := by
    intro u v
    omega
  have hinner_int : ∀ (t1 : ℝ),
      (∫ (t2 : ℝ) in (0 : ℝ)..(1 : ℝ),
        (∏ j ∈ Finset.range k, ((1 : ℂ) + x1 (b ^ j) t1 * x1 (1 : ℕ) t2)) * Star.star (x1 w t2)) =
      ∑ u ∈ Layer, x1 (val u) t1 := by
    intro t1
    have hp2 : ∀ (t2 : ℝ),
        (∏ j ∈ Finset.range k, ((1 : ℂ) + x1 (b ^ j) t1 * x1 (1 : ℕ) t2)) * Star.star (x1 w t2) =
        ∑ u ∈ (Finset.range k).powerset, x1 (val u) t1 * eZ ((u.card : ℤ) - (w : ℤ)) t2 := by
      intro t2
      rw [hprod_one_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib, hx1_prod u (fun j => b ^ j) t1, hx1_prod u (fun _ => (1 : ℕ)) t2]
      have hcard_one : (∑ _j ∈ u, (1 : ℕ)) = u.card := by simp
      rw [hcard_one, mul_assoc, hx1_mul_star u.card w t2]
    simp_rw [hp2]
    rw [intervalIntegral.integral_finsetSum (fun u _ =>
      (continuous_const.mul (heZ_cont ((u.card : ℤ) - (w : ℤ)))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul, hint_eZ, hsub_zero, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    have hlayer_eq : ((Finset.range k).powerset.filter fun u => u.card = w) = Layer := by
      ext u
      simp [Layer, Finset.mem_powersetCard, Finset.mem_powerset]
    rw [hlayer_eq]
  have houter_point : ∀ (t1 : ℝ),
      (∫ (t2 : ℝ) in (0 : ℝ)..(1 : ℝ),
        (∏ j ∈ Finset.range k, ((1 : ℂ) + x1 (b ^ j) t1 * x1 (1 : ℕ) t2)) * Star.star (x1 w t2)) *
        Star.star (∑ n ∈ E, x1 n t1) =
      ∑ u ∈ Layer, ∑ n ∈ E, eZ ((val u : ℤ) - (n : ℤ)) t1 := by
    intro t1
    rw [hinner_int t1, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact hx1_mul_star (val u) n t1
  have hint_eq :
      (∫ (t1 : ℝ) in (0 : ℝ)..(1 : ℝ),
        (∫ (t2 : ℝ) in (0 : ℝ)..(1 : ℝ),
          (∏ j ∈ Finset.range k, ((1 : ℂ) + x1 (b ^ j) t1 * x1 (1 : ℕ) t2)) * Star.star (x1 w t2)) *
          Star.star (∑ n ∈ E, x1 n t1)) =
      (↑({u ∈ Layer | val u ∈ E}.card) : ℂ) := by
    simp_rw [houter_point]
    rw [intervalIntegral.integral_finsetSum (fun u _ =>
      (continuous_finsetSum E (fun n _ => heZ_cont ((val u : ℤ) - (n : ℤ)))).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (heZ_cont _).intervalIntegrable _ _)]
    simp_rw [hint_eZ, hsub_zero]
    have hsum_E : ∀ u : Finset ℕ,
        (∑ n ∈ E, (if val u = n then (1 : ℂ) else 0)) = if val u ∈ E then (1 : ℂ) else 0 := by
      intro u
      exact Finset.sum_ite_eq E (val u) (fun _ => (1 : ℂ))
    simp_rw [hsum_E, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hint_eq]
  exact Complex.norm_natCast _
