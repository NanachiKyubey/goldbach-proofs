import Goldbach.PowerSavingDefs
import Goldbach.ModelCountAux5

/-! Grouped lengths and the finite Fourier transform of the product cutoff. -/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace Boxes

private lemma crossing {ι : Type*} [DecidableEq ι] (D : ι → ℝ) {R : ℝ} (hR : 1 < R)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ R) (s : Finset ι) (hs : R ≤ ∏ i ∈ s, D i) :
    ∃ t ⊆ s, R ≤ ∏ i ∈ t, D i ∧ (∏ i ∈ t, D i) ≤ R * R := by
  induction s using Finset.induction_on with
  | empty => simp at hs; linarith
  | @insert a s ha ih =>
    by_cases h : R ≤ ∏ i ∈ s, D i
    · obtain ⟨t, ht, hlo, hhi⟩ := ih h
      exact ⟨t, ht.trans (subset_insert _ _), hlo, hhi⟩
    · refine ⟨_, Subset.rfl, hs, ?_⟩
      rw [prod_insert ha]
      exact mul_le_mul (hD a).2 (le_of_not_ge h) (prod_nonneg fun i _ => (hD i).1)
        (by linarith)

theorem group_lengths : ps_group_lengths := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX l D _ _ hD hfull
  have hx : 1 < x X := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hmargin := p.margin
  unfold rangeGap at hmargin
  have hbu : b p < u p := by unfold b u a c; linarith [p.s_pos]
  have hr : 0 < r p := by unfold r u a c; linarith [p.c_lt, p.s_pos]
  have hR := Real.one_lt_rpow hx hr
  have hru : r p ≤ u p := by unfold r at *; linarith
  have hprod : ∃ I : Finset (Fin l), x X ^ r p ≤ ∏ i ∈ I, (D i : ℝ) ∧
      (∏ i ∈ I, (D i : ℝ)) ≤ x X ^ u p := by
    by_cases hl : ∃ i, x X ^ r p ≤ (D i : ℝ)
    · obtain ⟨i, hi⟩ := hl
      refine ⟨{i}, by simpa using hi, ?_⟩
      simpa using (hD i).2.trans (Real.rpow_le_rpow_of_exponent_le hx.le hbu.le)
    · push Not at hl
      obtain ⟨I, _, hlo, hhi⟩ := crossing (fun i => (D i : ℝ)) hR
        (fun i => ⟨Nat.cast_nonneg _, (hl i).le⟩) univ
        ((Real.rpow_le_rpow_of_exponent_le hx.le hru).trans hfull.le)
      refine ⟨I, hlo, hhi.trans_eq ?_⟩
      rw [← Real.rpow_add (by linarith : 0 < x X)]
      congr 1
      unfold r
      ring
  obtain ⟨I, hlo, hhi⟩ := hprod
  have hp : 1 < ∏ i ∈ Iᶜ, (D i : ℝ) := by
    rw [← prod_mul_prod_compl I] at hfull
    by_contra! h
    have := mul_le_mul_of_nonneg_left h (prod_nonneg fun (i : Fin l) (_ : i ∈ I) => Nat.cast_nonneg (D i))
    linarith
  refine ⟨I, ?_, ?_, hlo, hhi, ?_⟩
  · by_contra! h
    simp [h] at hlo
    linarith
  · by_contra! h
    simp [h] at hp
  · exact_mod_cast hp

private def modes (U v h : ℕ) : ℂ :=
  (∑ l ∈ range (v + 1), e ((l : ℝ) * (-(h : ℝ) / U))) / U

private lemma geom_range (v : ℕ) (y : ℝ) :
    (∑ l ∈ range v, e ((l : ℝ) * y)) = intervalGeom 0 v y := by
  unfold intervalGeom
  rw [zero_add]
  apply sum_nbij' (fun l : ℕ => (l : ℤ)) Int.toNat
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨h0, hv⟩ := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  · simp
  · intro i hi
    exact Int.toNat_of_nonneg (mem_Ico.mp hi).1
  · simp

private lemma modeWeight_on_range (N h : ℕ) (hh : h ≤ U_N N) :
    modeWeight N h = 2 / (1 + ((min h (U_N N - h) : ℕ) : ℝ)) := by
  rw [Nat.cast_min, Nat.cast_sub hh]
  rfl

private lemma modes_norm (geom : ps_interval_geom) (N v h : ℕ) (hv : v < U_N N)
    (hh : h < U_N N) : ‖modes (U_N N) v h‖ ≤ modeWeight N h := by
  let U := U_N N
  have hU : 0 < (U : ℝ) := by dsimp [U, U_N]; positivity
  let y := -(h : ℝ) / U
  have hb := geom 0 (v+1) y
  change ‖(∑ l ∈ range (v+1), e ((l : ℝ) * y)) / (U : ℂ)‖ ≤ _
  rw [norm_div, geom_range, Complex.norm_natCast, modeWeight_on_range N h hh.le]
  by_cases hh0 : h = 0
  · subst h
    simp only [Nat.zero_min, Nat.cast_zero, add_zero, div_one]
    apply (div_le_iff₀ hU).2
    have hv' : v + 1 ≤ U := hv
    have hv'' := (show (v+1 : ℕ) ≤ (U : ℝ) by exact_mod_cast hv')
    linarith [hb.1]
  · let d := min h (U - h)
    have hd : 0 < d := lt_min (Nat.pos_of_ne_zero hh0) (Nat.sub_pos_of_lt hh)
    have hdy : (d : ℝ) / U ≤ torusDist y := by
      have h₁ : (d : ℝ) ≤ h := by exact_mod_cast min_le_left h (U-h)
      have h₂ : (d : ℝ) ≤ (U : ℝ) - h := by
        rw [← Nat.cast_sub (le_of_lt hh : h ≤ U)]
        exact_mod_cast min_le_right h (U-h)
      unfold torusDist
      rcases le_or_gt 0 (round y) with hz | hz
      · have hz' : (0 : ℝ) ≤ (round y : ℤ) := by exact_mod_cast hz
        apply le_trans _ (neg_le_abs _)
        calc
          _ ≤ (h : ℝ)/U := div_le_div_of_nonneg_right h₁ hU.le
          _ ≤ -(y - (round y : ℤ)) := by
            change _ ≤ -(-(h:ℝ)/U - (round y : ℤ))
            rw [neg_div]
            linarith only [hz']
      · have hz' : ((round y : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show round y ≤ -1 by omega)
        apply le_trans _ (le_abs_self _)
        calc
          _ ≤ ((U:ℝ)-h)/U := div_le_div_of_nonneg_right h₂ hU.le
          _ = 1 + y := by dsimp only [y]; field_simp; ring
          _ ≤ _ := by linarith only [hz']
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hy := (div_pos hd' hU).trans_le hdy
    have hgeom := hb.2 hy
    change _ ≤ 2 / (1 + (d : ℝ))
    calc
      _ ≤ (1 / (2 * torusDist y)) / U := div_le_div_of_nonneg_right hgeom hU.le
      _ ≤ (1 / (2 * ((d : ℝ) / U))) / U := by
        gcongr
      _ = 1 / (2 * (d : ℝ)) := by field_simp
      _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith

private lemma modes_invert (U v n : ℕ) (hU : 0 < U) (hv : v < U) (hn : n < U) :
    (∑ h ∈ range U, modes U v h * e ((h : ℝ) * n / U)) = if n ≤ v then 1 else 0 := by
  have hUc : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  simp only [modes, div_mul_eq_mul_div, ← sum_div]
  calc
    _ = (∑ l ∈ range (v+1), ∑ h ∈ range U, e (((n : ℤ) - l : ℤ) * (h : ℝ) / U)) / U := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [sum_mul]
      apply sum_congr rfl
      intro l _
      rw [← Fourier.e_add]
      congr 1
      push_cast
      ring
    _ = (∑ l ∈ range (v+1), if l = n then (U : ℂ) else 0) / U := by
      congr 1
      apply sum_congr rfl
      intro l hl
      rw [Fourier.sum_e_range U hU]
      congr 1
      apply propext
      constructor
      · intro hd
        have hlv := mem_range.mp hl
        have he := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      · rintro rfl
        simp
    _ = _ := by
      simp [mem_range, apply_ite (fun z : ℂ => z / U), hUc]

private lemma weights_sum (N : ℕ) :
    (∑ h ∈ range (U_N N), modeWeight N h) ≤ 6 * (1 + Real.log (U_N N)) := by
  let U := U_N N
  let f := fun j : ℕ => 2 * ((j+1 : ℕ) : ℝ)⁻¹
  have hmajor (j : ℕ) (hj : j < U) : modeWeight N j ≤ f j + f (U-1-j) := by
    have hre : U - 1 - j + 1 = U - j := by omega
    have hj0 : 0 < U-j := Nat.sub_pos_of_lt hj
    rw [modeWeight_on_range N j hj.le]
    change 2 / (1 + ((min j (U-j) : ℕ) : ℝ)) ≤ _
    dsimp only [f]
    rw [hre]
    by_cases h : j ≤ U-j
    · rw [min_eq_left h, Nat.cast_add_one, add_comm (1:ℝ), div_eq_mul_inv]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h)]
      have h' : 2 / (1 + ((U-j : ℕ) : ℝ)) ≤ 2 * ((U-j : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        gcongr
        linarith
      exact h'.trans (le_add_of_nonneg_left (by positivity))
  have hsum : ∑ j ∈ range U, f j ≤ 2 * (1 + Real.log U) := by
    have hh := ModelCount.harm_le U
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at hh
    simp only [Nat.add_sub_cancel, Nat.add_comm 1] at hh
    simpa only [f, ← mul_sum] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  have hlog : 0 ≤ Real.log U := Real.log_nonneg (by dsimp [U,U_N]; norm_cast; omega)
  calc
    _ ≤ ∑ j ∈ range U, (f j + f (U-1-j)) := sum_le_sum fun j hj => hmajor j (mem_range.mp hj)
    _ = (∑ j ∈ range U, f j) + ∑ j ∈ range U, f j := by rw [sum_add_distrib, sum_range_reflect]
    _ ≤ _ := by change _ ≤ 6 * (1 + Real.log U); linarith

theorem cutoff_modes (geom : ps_interval_geom) : ps_cutoff_modes := by
  intro bound N hN
  let v := fun m : ℕ => min (2*N) (bound/m)
  have hv (m : ℕ) : v m < U_N N := Nat.lt_succ_of_le (min_le_left _ _)
  refine ⟨fun m h => modes (U_N N) (v m) h, fun m h _ hh => modes_norm geom N _ h (hv m) hh,
    ?_, weights_sum N⟩
  intro m n hm hn
  have hn' := (mem_Ico.mp hn).2
  rw [modes_invert _ _ _ (by unfold U_N; omega) (hv m) (by unfold U_N; omega)]
  have hiff : n ≤ v m ↔ m*n ≤ bound := by
    simp only [v, le_min_iff, Nat.le_div_iff_mul_le hm, Nat.mul_comm n m]
    exact and_iff_right hn'.le
  simp only [hiff]

end Boxes
end
end Goldbach
