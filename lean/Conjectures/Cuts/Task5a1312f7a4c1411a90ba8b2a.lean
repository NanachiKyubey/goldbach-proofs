import Mathlib
import Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68

/-!
The digit recursion and support count are those in
Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68. The estimate uses a pair of
three-step paths with a common endpoint, followed by averaging over the
inverse branches of multiplication by the base.
-/

open MeasureTheory
open scoped BigOperators

namespace Conjectures.Cuts.DigitMoment

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (↑((2 : ℝ) * Real.pi * t) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem phase_int (x : ℤ) : phase x = 1 := by
  rw [phase, Complex.exp_eq_one_iff]
  refine ⟨x, ?_⟩
  push_cast
  ring_nf

private theorem phase_eq_one {x : ℝ} (h : phase x = 1) : ∃ z : ℤ, x = z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
  have hIm := congrArg Complex.im hz
  simp [Complex.mul_im, Complex.mul_re] at hIm
  exact ⟨z, (mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0)) (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hIm)⟩

private theorem phase_cast_mul (t : ℝ) (n : ℕ) : phase ((n : ℝ) * t) = phase t ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem phase_distance (x y : ℝ) :
    ‖phase x - phase y‖ = ‖phase (x - y) - 1‖ := by
  have e : x = (x - y) + y := by ring
  calc
    _ = ‖(phase (x - y) - 1) * phase y‖ := by
      rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
    _ = _ := by rw [norm_mul, phase_norm, mul_one]

private theorem norm_pow_sub (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) :
    ‖z ^ m - 1‖ ≤ (m : ℝ) * ‖z - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : z ^ (m + 1) - 1 = (z ^ m - 1) * z + (z - 1) := by rw [pow_succ]; ring
    rw [h]
    calc
      _ ≤ ‖(z ^ m - 1) * z‖ + ‖z - 1‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * ‖z - 1‖ + ‖z - 1‖ := by
        rw [norm_mul, hz, mul_one]
        exact add_le_add_left ih _
      _ = _ := by push_cast; ring

private theorem phase_dist_mul {H d : ℕ} (hd : 0 < d) (hdiv : d ∣ H) (t : ℝ) :
    ‖phase ((H : ℝ) * t) - 1‖ ≤ (H : ℝ) * ‖phase ((d : ℝ) * t) - 1‖ := by
  obtain ⟨m, rfl⟩ := hdiv
  have hm : m ≤ d * m := by simpa using Nat.mul_le_mul_right m hd
  have he : phase ((↑(d * m) : ℝ) * t) = phase ((d : ℝ) * t) ^ m := by
    rw [← phase_cast_mul]
    push_cast
    ring_nf
  rw [he]
  exact (norm_pow_sub _ (phase_norm _) _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (norm_nonneg _))

private theorem two_phase_saving {δ : ℝ} (hδ : 0 ≤ δ) (x y : ℝ)
    (h : δ ≤ ‖phase x - phase y‖) :
    ‖phase x + phase y‖ ≤ 2 - δ ^ 2 / 4 := by
  have hpar := parallelogram_law_with_norm ℂ (phase x) (phase y)
  rw [phase_norm, phase_norm] at hpar
  have hsum := norm_add_le (phase x) (phase y)
  rw [phase_norm, phase_norm] at hsum
  have hsq := pow_le_pow_left₀ hδ h 2
  nlinarith [mul_nonneg (norm_nonneg (phase x + phase y))
    (show 0 ≤ 2 - ‖phase x + phase y‖ by linarith)]

private noncomputable def gate (δ ρ t : ℝ) : ℝ :=
  if ‖phase t - 1‖ < δ then 1 else ρ

private theorem gate_range {δ ρ : ℝ} (hr₀ : 0 ≤ ρ) (hr₁ : ρ ≤ 1) (t : ℝ) :
    0 ≤ gate δ ρ t ∧ gate δ ρ t ≤ 1 := by
  unfold gate
  split <;> constructor <;> linarith

private theorem gate_measurable (δ ρ : ℝ) : Measurable (gate δ ρ) := by
  have hc : Continuous phase := by unfold phase; fun_prop
  unfold gate
  exact Measurable.ite
    (measurableSet_lt (hc.measurable.sub measurable_const).norm measurable_const)
    measurable_const measurable_const

private theorem gate_periodic (δ ρ : ℝ) : Function.Periodic (gate δ ρ) 1 := by
  intro t
  have h : phase 1 = 1 := by exact_mod_cast (phase_int 1)
  simp [gate, phase_add, h]

private theorem separated_branches (b : ℕ) (hb : 2 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (i j : ℕ), i < b → j < b → i ≠ j →
      2 * δ ≤ ‖phase (((i : ℝ) - j) / b) - 1‖ := by
  classical
  let S := ((Finset.range b).product (Finset.range b)).filter (fun z => z.1 ≠ z.2)
  let f : ℕ × ℕ → ℝ := fun z => ‖phase (((z.1 : ℝ) - z.2) / b) - 1‖
  have hS : S.Nonempty := ⟨(0, 1), by simp [S]; omega⟩
  have hf : ∀ z ∈ S, 0 < f z := by
    intro ⟨i, j⟩ hz
    have hpair := Finset.mem_filter.mp hz
    obtain ⟨hi', hj'⟩ := Finset.mem_product.mp hpair.1
    refine norm_pos_iff.mpr fun h => ?_
    obtain ⟨z, hz'⟩ := phase_eq_one (sub_eq_zero.mp h)
    have hb' : (0 : ℝ) < b := by positivity
    have hi : (i : ℝ) < b := by exact_mod_cast Finset.mem_range.mp hi'
    have hj : (j : ℝ) < b := by exact_mod_cast Finset.mem_range.mp hj'
    have hlo : (-1 : ℝ) < (z : ℝ) := by
      rw [← hz']
      apply (lt_div_iff₀ hb').2
      linarith [Nat.cast_nonneg (α := ℝ) i]
    have hhi : (z : ℝ) < 1 := by
      rw [← hz']
      apply (div_lt_iff₀ hb').2
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hzi : z = 0 := by
      have hlo' : (-1 : ℤ) < z := by exact_mod_cast hlo
      have hhi' : z < 1 := by exact_mod_cast hhi
      omega
    have hh : (i : ℝ) = j := by
      rw [hzi, Int.cast_zero, div_eq_zero_iff] at hz'
      rcases hz' with h | h
      · linarith
      · exact (hb'.ne' h).elim
    exact hpair.2 (by exact_mod_cast hh)
  obtain ⟨z, hz, hmin⟩ := S.exists_min_image f hS
  refine ⟨min 1 (f z / 2), lt_min (by norm_num) (by linarith [hf z hz]),
    min_le_left _ _, fun i j hi hj hij => ?_⟩
  have := hmin (i, j) (by simpa [S] using And.intro (And.intro hi hj) hij)
  have := min_le_right (1 : ℝ) (f z / 2)
  linarith


private theorem gate_sum {b : ℕ} {δ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hsep : ∀ (i j : ℕ), i < b → j < b → i ≠ j →
      2 * δ ≤ ‖phase (((i : ℝ) - j) / b) - 1‖) (m : ℕ) (t : ℝ) :
    (∑ i ∈ Finset.range b, gate δ ρ ((t + (i : ℝ)) / b) ^ m) ≤
      1 + ((b : ℝ) - 1) * ρ ^ m := by
  classical
  let P : ℕ → Prop := fun i => ‖phase ((t + (i : ℝ)) / b) - 1‖ < δ
  let S := (Finset.range b).filter P
  have hS : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', hiP⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hjP⟩ := Finset.mem_filter.mp hj
    by_contra hne
    have hh := hsep i j (Finset.mem_range.mp hi') (Finset.mem_range.mp hj') hne
    have hdiff : (t + (i : ℝ)) / b - (t + (j : ℝ)) / b = ((i : ℝ) - j) / b := by
      ring
    rw [← hdiff, ← phase_distance] at hh
    have htri := norm_sub_le (phase ((t + (i : ℝ)) / b) - 1)
      (phase ((t + (j : ℝ)) / b) - 1)
    rw [sub_sub_sub_cancel_right] at htri
    dsimp [P] at hiP hjP
    linarith
  have hpow : ρ ^ m ≤ 1 := pow_le_one₀ hρ hρ₁
  calc
    _ = ∑ i ∈ Finset.range b, ((if P i then 1 - ρ ^ m else 0) + ρ ^ m) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i
      · have he : gate δ ρ ((t + (i : ℝ)) / b) = 1 := ite_eq_left hi
        simp [he, hi]
      · have he : gate δ ρ ((t + (i : ℝ)) / b) = ρ := ite_eq_right hi
        simp [he, hi]
    _ = (S.card : ℝ) * (1 - ρ ^ m) + (b : ℝ) * ρ ^ m := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [S, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hSc : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
      nlinarith [mul_nonneg (sub_nonneg.mpr hSc) (sub_nonneg.mpr hpow)]

private noncomputable def envelope (b : ℕ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => g t * envelope b g n ((b : ℝ) * t)

private theorem envelope_append (b : ℕ) (g : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    envelope b g (k + 1) t = envelope b g k t * g ((b : ℝ) ^ k * t) := by
  induction k generalizing t with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope, ih, envelope, pow_succ]
    ring_nf

private theorem envelope_range (b : ℕ) (g : ℝ → ℝ)
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (k : ℕ) (t : ℝ) :
    0 ≤ envelope b g k t ∧ envelope b g k t ≤ 1 := by
  induction k generalizing t with
  | zero => simp [envelope]
  | succ k ih =>
    exact ⟨mul_nonneg (hg _).1 (ih _).1, (mul_le_mul_of_nonneg_right (hg _).2 (ih _).1).trans (by simpa using (ih _).2)⟩

private theorem envelope_measurable (b : ℕ) {g : ℝ → ℝ} (hg : Measurable g) (k : ℕ) :
    Measurable (envelope b g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact hg.mul (ih.comp (measurable_const.mul measurable_id))

private theorem period_nat {g : ℝ → ℝ} (hg : Function.Periodic g 1) (i : ℕ) (t : ℝ) :
    g (t + (i : ℝ)) = g t := by
  simpa [nsmul_eq_mul] using hg.nsmul i t

private theorem envelope_periodic (b : ℕ) {g : ℝ → ℝ} (hg : Function.Periodic g 1) (k : ℕ) :
    Function.Periodic (envelope b g k) 1 := by
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    simp only [envelope, hg t, mul_add, mul_one, period_nat ih]

private theorem intervalIntegrable_bounded {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (a z : ℝ) :
    IntervalIntegrable f volume a z := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a z :=
    intervalIntegrable_const
  rw [intervalIntegrable_iff] at hc ⊢
  exact (show Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.uIoc a z)) from hc).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun t => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (h t).1] using (h t).2)

private theorem integral_rescale {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hI : ∀ a z, IntervalIntegrable f volume a z) {d : ℕ} (hd : 0 < d) :
    (∫ t in (0 : ℝ)..1, f ((d : ℝ) * t)) = ∫ t in (0 : ℝ)..1, f t := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left f hd']
  have h := hf.intervalIntegral_add_zsmul_eq (d : ℤ) 0 hI
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at h
  simp [h, hd']

private theorem integral_envelope_step (b : ℕ) (hb : 0 < b) {g f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hgM : Measurable g) (hfM : Measurable f)
    (hgR : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hfR : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (A : ℝ) (hA : ∀ t : ℝ, ∑ i ∈ Finset.range b, g ((t + (i : ℝ)) / b) ≤ A) :
    (∫ t in (0 : ℝ)..1, g t * f ((b : ℝ) * t)) ≤
      (A / (b : ℝ)) * ∫ t in (0 : ℝ)..1, f t := by
  have hbR : (0 : ℝ) < b := by positivity
  let F : ℝ → ℝ := fun t => g t * f ((b : ℝ) * t)
  let F' (i : ℕ) : ℝ → ℝ := fun t => g ((t + (i : ℝ)) / b) * f t
  have hF : ∀ a z, IntervalIntegrable F volume a z := by
    apply intervalIntegrable_bounded
    · exact hgM.mul (hfM.comp (measurable_const.mul measurable_id))
    · exact fun t => ⟨mul_nonneg (hgR _).1 (hfR _).1, (mul_le_mul_of_nonneg_right (hgR _).2 (hfR _).1).trans (by simpa using (hfR _).2)⟩
  have hF' (i : ℕ) : IntervalIntegrable (F' i) volume (0 : ℝ) 1 := by
    apply intervalIntegrable_bounded
    · exact (hgM.comp (measurable_id.add measurable_const |>.div_const _)).mul hfM
    · exact fun t => ⟨mul_nonneg (hgR _).1 (hfR _).1, (mul_le_mul_of_nonneg_right (hgR _).2 (hfR _).1).trans (by simpa using (hfR _).2)⟩
  have hsub (i : ℕ) : (∫ t in (0 : ℝ)..1, F' i t) =
      (b : ℝ) * (∫ t in ((i : ℝ) / b)..(((i + 1 : ℕ) : ℝ) / b), F t) := by
    have hf' (t : ℝ) : F' i t = F ((i : ℝ) / b + t / b) := by
      unfold F' F
      rw [add_comm t (i : ℝ), add_div]
      have he : (b : ℝ) * ((i : ℝ) / b + t / b) = t + (i : ℝ) := by
        field_simp
        ring
      rw [he, period_nat hf]
    simp_rw [hf']
    rw [intervalIntegral.integral_comp_add_div F hbR.ne']
    simp [Nat.cast_add, add_div, smul_eq_mul]
  have hsum : (∫ t in (0 : ℝ)..1, F t) =
      (∑ i ∈ Finset.range b, ∫ t in (0 : ℝ)..1, F' i t) / (b : ℝ) := by
    simp_rw [hsub]
    rw [← Finset.mul_sum, mul_comm, mul_div_cancel_right₀ _ hbR.ne']
    have := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (a := fun i : ℕ => (i : ℝ) / b) (n := b) fun k _ => hF _ _
    simpa [hbR.ne'] using this.symm
  change (∫ t in (0 : ℝ)..1, F t) ≤ _
  rw [hsum, ← intervalIntegral.integral_finsetSum (fun i _ => hF' i),
    ← mul_div_right_comm]
  apply div_le_div_of_nonneg_right _ hbR.le
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · have he : (fun t => ∑ i ∈ Finset.range b, F' i t) = ∑ i ∈ Finset.range b, F' i := by
      funext t
      simp [Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum _ (fun i _ => hF' i)
  · exact (intervalIntegrable_bounded hfM hfR _ _).const_mul _
  · intro t _
    simp only [F', ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hA t) (hfR t).1

private theorem integral_envelope (b : ℕ) (hb : 0 < b) {g : ℝ → ℝ}
    (hgP : Function.Periodic g 1) (hgM : Measurable g) (hgR : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    {A : ℝ} (hA₀ : 0 ≤ A)
    (hA : ∀ t : ℝ, ∑ i ∈ Finset.range b, g ((t + (i : ℝ)) / b) ≤ A) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, envelope b g k t) ≤ (A / (b : ℝ)) ^ k := by
  induction k with
  | zero => simp [envelope]
  | succ k ih =>
    rw [pow_succ']
    exact (integral_envelope_step b hb (envelope_periodic b hgP k) hgM
      (envelope_measurable b hgM k) hgR (envelope_range b g hgR k) A hA).trans
        (mul_le_mul_of_nonneg_left ih (by positivity))


open Task1a8aa0206aba2aaafc6f8c68_aux (chi W G)

private theorem chi_phase (n : ℕ) (t : ℝ) : chi n t = phase ((n : ℝ) * t) := rfl

private theorem g_succ (b : ℕ) (D : Finset ℕ) (k d : ℕ) (t : ℝ) :
    G b D (k + 1) d t = chi (d * b ^ (k + 1)) t * ∑ a ∈ D.erase d, G b D k a t := by
  change chi (d * b ^ (k + 1)) t * (∑ a ∈ D.filter (fun a => a ≠ d), G b D k a t) = _
  rw [Finset.filter_ne']

private theorem choose_pair {D : Finset ℕ} (hD : 3 ≤ D.card) {d : ℕ} (hd : d ∈ D) :
    ∃ v ∈ D.erase d, ∃ w ∈ D.erase d, v < w := by
  have hc := Finset.card_erase_of_mem hd
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (show 1 < (D.erase d).card by omega)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨v, hv, w, hw, h⟩
  · exact ⟨w, hw, v, hv, h⟩

private theorem g_step (b : ℕ) (D : Finset ℕ) (k : ℕ) (t M : ℝ)
    (hM : ∀ a ∈ D, ‖G b D k a t‖ ≤ M) (d : ℕ) (hd : d ∈ D) :
    ‖G b D (k + 1) d t‖ ≤ ((D.card - 1 : ℕ) : ℝ) * M := by
  rw [g_succ, norm_mul, chi_phase, phase_norm, one_mul]
  calc
    _ ≤ ∑ a ∈ D.erase d, ‖G b D k a t‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ D.erase d, M :=
      Finset.sum_le_sum fun a ha => hM a (Finset.mem_of_mem_erase ha)
    _ = _ := by simp [nsmul_eq_mul, Finset.card_erase_of_mem hd]

private def paths (D : Finset ℕ) (d : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (D.erase d).sigma fun a => (D.erase a).sigma fun c => D.erase c

private theorem paths_card (D : Finset ℕ) (d : ℕ) (hd : d ∈ D) :
    (paths D d).card = (D.card - 1) ^ 3 := by
  unfold paths
  simp only [Finset.card_sigma]
  have hd' : (D.erase d).card = D.card - 1 := Finset.card_erase_of_mem hd
  calc
    (∑ a ∈ D.erase d, ∑ c ∈ D.erase a, (D.erase c).card) =
        ∑ a ∈ D.erase d, ∑ _c ∈ D.erase a, (D.card - 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_congr rfl fun c hc =>
        Finset.card_erase_of_mem (Finset.mem_of_mem_erase hc)
    _ = ∑ _a ∈ D.erase d, (D.card - 1) * (D.card - 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Finset.card_erase_of_mem (Finset.mem_of_mem_erase ha)]
    _ = _ := by simp [Finset.sum_const, hd', pow_succ, Nat.mul_assoc]

private theorem g_three (b : ℕ) (D : Finset ℕ) (k d : ℕ) (t : ℝ) :
    G b D (k + 3) d t = chi (d * b ^ (k + 3)) t *
      ∑ z ∈ paths D d, chi (z.1 * b ^ (k + 2)) t *
        (chi (z.2.1 * b ^ (k + 1)) t * G b D k z.2.2 t) := by
  rw [show k + 3 = k + 2 + 1 by omega, g_succ]
  congr 1
  simp only [paths, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [show k + 2 = k + 1 + 1 by omega, g_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [g_succ, Finset.mul_sum, Finset.mul_sum]

private theorem g_three_bound {b : ℕ} (D : Finset ℕ)
    (hD : 3 ≤ D.card) (hDb : D ⊆ Finset.range b) {δ : ℝ} (hδ₀ : 0 < δ)
    (k : ℕ) (t M : ℝ)
    (hM : ∀ a ∈ D, ‖G b D k a t‖ ≤ M)
    (d : ℕ) (hd : d ∈ D) :
    let q : ℝ := (D.card - 1 : ℕ)
    let H : ℝ := b.factorial
    let c := (δ/H)^2/4
    let ρ := 1 - c/q^3
    ‖G b D (k + 3) d t‖ ≤ q^3 * gate δ ρ (H * ((b : ℝ) ^ (k + 2) * t)) * M := by
  dsimp only
  let q : ℝ := (D.card - 1 : ℕ)
  let H : ℝ := b.factorial
  let c := (δ/H)^2/4
  let y := (b : ℝ) ^ (k + 2) * t
  let R := paths D d
  let f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℂ := fun z =>
    chi (z.1 * b ^ (k + 2)) t * (chi (z.2.1 * b ^ (k + 1)) t * G b D k z.2.2 t)
  change ‖G b D (k + 3) d t‖ ≤ q^3 * gate δ (1 - c/q^3) (H*y) * M
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < D.card - 1)
  have hH : 0 < H := by dsimp [H]; exact_mod_cast Nat.factorial_pos b
  have hcard : (R.card : ℝ) = q ^ 3 := by
    dsimp [R, q]
    rw [paths_card D d hd, Nat.cast_pow]
  have hterm : ∀ z ∈ R, ‖f z‖ ≤ M := by
    intro z hz
    have hmem := (Finset.mem_sigma.mp (Finset.mem_sigma.mp hz).2).2
    simp only [f, norm_mul, chi_phase, phase_norm, one_mul]
    exact hM z.2.2 (Finset.mem_of_mem_erase hmem)
  rw [g_three, norm_mul, chi_phase, phase_norm, one_mul]
  change ‖∑ z ∈ R, f z‖ ≤ _
  by_cases hgood : ‖phase (H*y) - 1‖ < δ
  · rw [gate, ite_eq_left hgood, mul_one]
    calc
      _ ≤ ∑ z ∈ R, ‖f z‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ R, M := Finset.sum_le_sum hterm
      _ = _ := by simp [nsmul_eq_mul, hcard]
  have hbad : δ ≤ ‖phase (H*y) - 1‖ := le_of_not_gt hgood
  obtain ⟨v, hv, w, hw, hvw⟩ := choose_pair hD hd
  obtain ⟨hvd, hvD⟩ := Finset.mem_erase.mp hv
  obtain ⟨hwd, hwD⟩ := Finset.mem_erase.mp hw
  let p : Σ _ : ℕ, Σ _ : ℕ, ℕ := ⟨v, ⟨d, v⟩⟩
  let z : Σ _ : ℕ, Σ _ : ℕ, ℕ := ⟨w, ⟨d, v⟩⟩
  have hp : p ∈ R := by
    exact Finset.mem_sigma.mpr ⟨hv, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hvd, hd⟩, hv⟩⟩
  have hz : z ∈ R := by
    exact Finset.mem_sigma.mpr ⟨hw, Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hwd, hd⟩, hv⟩⟩
  have hzp : z ≠ p := fun he => hvw.ne' (congrArg Sigma.fst he)
  have hz' : z ∈ R.erase p := Finset.mem_erase.mpr ⟨hzp, hz⟩
  let rest := (R.erase p).erase z
  have hrest : (rest.card : ℝ) + 2 = q^3 := by
    have he₁ := Finset.card_erase_add_one hp
    have he₂ := Finset.card_erase_add_one hz'
    have hcount : rest.card + 2 = R.card := by dsimp [rest]; omega
    rw [← hcard]
    exact_mod_cast hcount
  have hdvd : w - v ∣ b.factorial := by
    apply Nat.dvd_factorial (by omega)
    have hl := Finset.mem_range.mp (hDb hwD)
    omega
  have hdist : δ / H ≤ ‖phase ((w : ℝ) * y) - phase ((v : ℝ) * y)‖ := by
    have hh := hbad.trans (phase_dist_mul (by omega : 0 < w - v) hdvd y)
    have he : (w : ℝ) * y - (v : ℝ) * y = (↑(w-v) : ℝ) * y := by
      rw [Nat.cast_sub hvw.le]
      ring
    rw [phase_distance, he]
    apply (div_le_iff₀ hH).2
    simpa [H, mul_comm] using hh
  have hpair : ‖f z + f p‖ ≤ (2 - c)*M := by
    have hh := two_phase_saving (div_nonneg hδ₀.le hH.le) ((w : ℝ)*y) ((v : ℝ)*y) hdist
    have he : f z + f p =
        (phase ((w : ℝ)*y) + phase ((v : ℝ)*y)) *
          (chi (d * b ^ (k+1)) t * G b D k v t) := by
      dsimp [f, p, z]
      rw [chi_phase (w * b ^ (k + 2)), chi_phase (v * b ^ (k + 2))]
      push_cast
      simp only [y, mul_assoc, add_mul]
    rw [he, norm_mul, norm_mul, chi_phase, phase_norm, one_mul]
    have hc : c ≤ 2 := by
      dsimp [c]
      linarith [norm_nonneg (phase ((w : ℝ) * y) + phase ((v : ℝ) * y))]
    exact mul_le_mul hh (hM _ hvD) (norm_nonneg _) (sub_nonneg.mpr hc)
  have hsplit : (∑ z ∈ R, f z) = (∑ z ∈ rest, f z) + (f z + f p) := by
    rw [← Finset.sum_erase_add R f hp, ← Finset.sum_erase_add (R.erase p) f hz']
    simp [rest, add_assoc]
  have hrestM : ‖∑ z ∈ rest, f z‖ ≤ (rest.card : ℝ)*M := by
    calc
      _ ≤ ∑ a ∈ rest, ‖f a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ rest, M := Finset.sum_le_sum fun a ha =>
        hterm _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha))
      _ = _ := by simp [nsmul_eq_mul]
  rw [gate, ite_eq_right hgood, hsplit]
  calc
    _ ≤ ‖∑ a ∈ rest, f a‖ + ‖f z + f p‖ := norm_add_le _ _
    _ ≤ (rest.card : ℝ)*M + (2-c)*M := add_le_add hrestM hpair
    _ = q^3 * (1-c/q^3) * M := by
      rw [← hrest]
      have hq' : (rest.card : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring



private noncomputable def rowHeight (b : ℕ) (D : Finset ℕ) (h : D.Nonempty)
    (t : ℝ) (k : ℕ) : ℝ :=
  D.sup' h (fun d => ‖G b D k d t‖) / ((D.card - 1 : ℕ) : ℝ)^k

private theorem rowHeight_le {b : ℕ} {D : Finset ℕ} {h : D.Nonempty}
    (hq : 0 < ((D.card - 1 : ℕ) : ℝ)) {t : ℝ} {k : ℕ} {R : ℝ} :
    rowHeight b D h t k ≤ R ↔
      ∀ a ∈ D, ‖G b D k a t‖ ≤ ((D.card - 1 : ℕ) : ℝ)^k * R := by
  rw [rowHeight, div_le_iff₀ (pow_pos hq _), Finset.sup'_le_iff, mul_comm R]

private theorem rowHeight_nonneg {b : ℕ} {D : Finset ℕ} (h : D.Nonempty) (t : ℝ) (k : ℕ) :
    0 ≤ rowHeight b D h t k := by
  obtain ⟨a, ha⟩ := h
  exact div_nonneg ((norm_nonneg (G b D k a t)).trans (Finset.le_sup' (fun d => ‖G b D k d t‖) ha)) (by positivity)

private theorem envelope_pow (b : ℕ) (f : ℝ → ℝ) (k m : ℕ) (t : ℝ) :
    envelope b f k t ^ m = envelope b (fun s => f s ^ m) k t := by
  induction k generalizing t with
  | zero => simp [envelope]
  | succ k ih => simp [envelope, mul_pow, ih]

private theorem Fourier_bound (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ)
    (hDb : D ⊆ Finset.range b) (hD : 3 ≤ D.card)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (t : ℝ) (k : ℕ) :
    let H : ℕ := b.factorial
    let ρ : ℝ := 1 - (δ / H)^2 / 4 / (((D.card - 1 : ℕ) : ℝ)^3)
    let S := W b D (k + 1)
    ∃ R : ℝ, 0 ≤ R ∧
        ‖∑ x ∈ S, chi x t‖ ≤ (S.card : ℝ) * R ∧
        R^3 ≤ envelope b (gate δ ρ) (k - 2) ((H : ℝ) * (b : ℝ)^2 * t) := by
  dsimp only
  let H : ℝ := b.factorial
  let q : ℝ := (D.card - 1 : ℕ)
  let ρ : ℝ := 1 - (δ/H)^2/4/q^3
  let S := W b D (k+1)
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  let R := rowHeight b D hne t
  have hq : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < D.card - 1)
  have hR₀ (i : ℕ) : 0 ≤ R i := rowHeight_nonneg hne t i
  have hrow (i : ℕ) : ∀ d ∈ D, ‖G b D i d t‖ ≤ q ^ i * R i :=
    (rowHeight_le hq).mp (le_refl (R i))
  have hsucc (i : ℕ) : R (i + 1) ≤ R i := by
    apply (rowHeight_le hq).mpr
    intro d hd
    calc
      _ ≤ q * (q ^ i * R i) := g_step b D i t _ (hrow i) d hd
      _ = _ := by change _ = q^(i+1)*R i; rw [pow_succ']; ring
  have hthree (i : ℕ) : R (i+3) ≤ gate δ ρ (H*((b : ℝ)^(i+2)*t)) * R i := by
    apply (rowHeight_le hq).mpr
    intro d hd
    calc
      _ ≤ q^3 * gate δ ρ (H*((b : ℝ)^(i+2)*t)) * (q^i * R i) :=
        g_three_bound D hD hDb hδ i t _ (hrow i) d hd
      _ = _ := by
        change _ = q^(i+3) * (gate δ ρ (H*((b : ℝ)^(i+2)*t)) * R i)
        rw [pow_add q i 3]
        ring
  have hR₁ (i : ℕ) : R i ≤ 1 := by
    induction i with
    | zero =>
      apply (rowHeight_le hq).mpr
      intro d _
      change ‖chi d t‖ ≤ q^0 * 1
      rw [chi_phase, phase_norm, pow_zero, mul_one]
    | succ i ih => exact (hsucc i).trans ih
  let x := H * (b : ℝ)^2 * t
  have hprod (i : ℕ) :
      R (i+2) * R (i+1) * R i ≤ envelope b (gate δ ρ) i x := by
    induction i with
    | zero =>
      change R 2 * R 1 * R 0 ≤ 1
      have h := (mul_le_mul_of_nonneg_right (hR₁ 2) (hR₀ 1)).trans
        (by simpa using hR₁ 1)
      exact (mul_le_mul_of_nonneg_right h (hR₀ 0)).trans (by simpa using hR₁ 0)
    | succ i ih =>
      have harg : H * ((b : ℝ)^(i+2) * t) = (b : ℝ)^i*x := by
        rw [pow_add]
        dsimp [x]
        ring
      have h := hthree i
      rw [harg] at h
      change R (i+3) * R (i+2) * R (i+1) ≤ envelope b (gate δ ρ) (i+1) x
      calc
        _ ≤ gate δ ρ ((b : ℝ)^i*x) * R i * R (i+2) * R (i+1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hR₀ _)) (hR₀ _)
        _ = (R (i+2) * R (i+1) * R i) * gate δ ρ ((b : ℝ)^i*x) := by ring
        _ ≤ envelope b (gate δ ρ) i x * gate δ ρ ((b : ℝ)^i*x) := by
          refine mul_le_mul_of_nonneg_right ih ?_
          unfold gate
          split
          · positivity
          · have hH : (1 : ℝ) ≤ H := by
              dsimp [H]
              exact_mod_cast Nat.factorial_pos b
            have hq₁ : (1 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ D.card - 1)
            have hfrac : δ / H ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
            have hc := pow_le_one₀ (div_nonneg hδ.le (by positivity)) hfrac (n := 2)
            have hq3 : 1 ≤ q^3 := one_le_pow₀ hq₁
            change 0 ≤ 1 - (δ/H)^2/4/q^3
            rw [sub_nonneg, div_le_iff₀ (pow_pos hq _)]
            nlinarith
        _ = _ := (envelope_append b (gate δ ρ) i x).symm
  have hb' := Conjectures.Cuts.Task1a8aa0206aba2aaafc6f8c68 b hb D hDb (by omega) k
  refine ⟨R k, hR₀ k, ?_, ?_⟩
  · change ‖∑ a ∈ S, chi a t‖ ≤ (S.card : ℝ) * R k
    have hW : (∑ a ∈ S, chi a t) = ∑ d ∈ D, G b D k d t := hb'.1 t
    have hCard : S.card = D.card * (D.card-1)^k := hb'.2
    rw [hW]
    calc
      _ ≤ ∑ d ∈ D, ‖G b D k d t‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ D, q^k*R k := Finset.sum_le_sum (hrow k)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hCard, Nat.cast_mul, Nat.cast_pow]; dsimp [q]; ring
  · change R k^3 ≤ envelope b (gate δ ρ) (k-2) x
    match k with
    | 0 => simpa [envelope] using pow_le_one₀ (hR₀ 0) (hR₁ 0) (n := 3)
    | 1 => simpa [envelope] using pow_le_one₀ (hR₀ 1) (hR₁ 1) (n := 3)
    | i + 2 =>
      change R (i+2)^3 ≤ envelope b (gate δ ρ) i x
      calc
        _ = R (i+2) * R (i+2) * R (i+2) := by ring
        _ ≤ R (i+2) * R (i+1) * R i := by
          have h := hsucc (i+1)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h (hR₀ _))
            (h.trans (hsucc i)) (hR₀ _) (mul_nonneg (hR₀ _) (hR₀ _))
        _ ≤ _ := hprod i


private theorem main (b : ℕ) (hb : 2 ≤ b) (D : Finset ℕ) (hDb : D ⊆ Finset.range b)
    (hD : 3 ≤ D.card) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      let S := W b D (k+1)
      (∫ t in (0 : ℝ)..1, ‖∑ n ∈ S, chi n t‖^(2*m)) ≤
        C * (S.card : ℝ)^(2*m) * (↑(b^(k+1)) : ℝ)^(-1+ε) := by
  obtain ⟨δ, hδ, hδ₁, hsep⟩ := separated_branches b hb
  let B : ℝ := b
  let H : ℕ := b.factorial
  let q : ℝ := (D.card - 1 : ℕ)
  let ρ : ℝ := 1 - (δ / H)^2 / 4 / q^3
  let r : ℝ := B ^ (-1+ε)
  have hb₀ : 0 < b := by omega
  have hB : 1 < B := by dsimp [B]; exact_mod_cast (by omega : 1 < b)
  have hB₀ : 0 < B := by linarith
  have hH : 0 < H := Nat.factorial_pos b
  have hH₁ : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ D.card - 1)
  have hq₀ : 0 < q := by linarith
  have hρ₀ : 0 ≤ ρ := by
    have hfrac : δ / (H : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hc := pow_le_one₀ (div_nonneg hδ.le (by positivity)) hfrac (n := 2)
    have hc' : 1 ≤ q^3 := one_le_pow₀ hq
    change 0 ≤ 1 - (δ / H)^2 / 4 / q^3
    rw [sub_nonneg, div_le_iff₀ (pow_pos hq₀ _)]
    nlinarith
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith [show 0 < (δ / (H : ℝ))^2 / 4 / q^3 by positivity]
  have hr₀ : 0 < r := Real.rpow_pos_of_pos hB₀ _
  have hr₁ : r ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hB (by linarith)).le
  have hεB : 1 < B ^ ε := Real.one_lt_rpow hB hε₀
  have hBr : B * r = B ^ ε := by
    dsimp [r]
    rw [mul_comm, ← Real.rpow_add_one hB₀.ne']
    congr 1
    ring
  have hsmall : 0 < (B ^ ε - 1) / (B-1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).eventually_lt_const hsmall)
  let m := max N 1
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  let p := 2*m
  have hNp : N ≤ p := by dsimp [p, m]; omega
  have htail := hN p hNp
  let A := 1 + (B - 1) * ρ^p
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hAr : A / B ≤ r := by
    apply (div_le_iff₀ hB₀).2
    rw [mul_comm r, hBr]
    have ht := (lt_div_iff₀ (sub_pos.mpr hB)).mp htail
    dsimp [A]
    nlinarith
  let u : ℝ → ℝ := fun t => gate δ ρ t ^ p
  have huM : Measurable u := (gate_measurable δ ρ).pow_const _
  have huP : Function.Periodic u 1 := by
    intro t
    exact congrArg (fun y : ℝ => y^p) (gate_periodic δ ρ t)
  have huR (t : ℝ) : 0 ≤ u t ∧ u t ≤ 1 :=
    ⟨pow_nonneg (gate_range hρ₀ hρ₁.le t).1 _,
      pow_le_one₀ (gate_range hρ₀ hρ₁.le t).1 (gate_range hρ₀ hρ₁.le t).2⟩
  refine ⟨3*m, by omega, (r^3)⁻¹, by positivity, ?_⟩
  intro k
  dsimp only
  let S := W b D (k+1)
  let f : ℝ → ℝ := envelope b u (k-2)
  let d : ℕ := H * b^2
  let K := (S.card : ℝ) ^ (2 * (3*m))
  have hd : 0 < d := by dsimp [d]; positivity
  have hfInt (a z : ℝ) : IntervalIntegrable f volume a z :=
    intervalIntegrable_bounded (envelope_measurable b huM _) (envelope_range b u huR _) a z
  have hKP (t : ℝ) : ‖∑ n ∈ S, chi n t‖ ^ (2*(3*m)) ≤ K * f ((d : ℝ) * t) := by
    obtain ⟨R, hR₀, hF, hR⟩ := Fourier_bound b hb D hDb hD hδ hδ₁ t k
    change ‖∑ n ∈ S, chi n t‖ ≤ (S.card : ℝ) * R at hF
    have hp : 2*(3*m) = 3*p := by dsimp [p]; omega
    have hx : (d : ℝ) * t = (H : ℝ)*B^2*t := by dsimp [d, B]; push_cast; rfl
    have hE : R^3 ≤ envelope b (gate δ ρ) (k-2) ((d : ℝ)*t) := by
      rw [hx]
      exact hR
    calc
      _ ≤ ((S.card : ℝ) * R) ^ (2*(3*m)) := pow_le_pow_left₀ (norm_nonneg _) hF _
      _ = K * (R^3)^p := by dsimp [K]; rw [mul_pow, ← pow_mul, hp]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [K]; positivity)
        change (R^3)^p ≤ envelope b u (k-2) ((d : ℝ)*t)
        rw [← envelope_pow]
        exact pow_le_pow_left₀ (pow_nonneg hR₀ _) hE _
  have hcont : Continuous (fun t : ℝ => ‖∑ n ∈ S, chi n t‖ ^ (2*(3*m))) := by
    unfold chi
    fun_prop
  have hright : IntervalIntegrable (fun t : ℝ => K * f ((d : ℝ)*t)) volume 0 1 :=
    (intervalIntegrable_bounded ((envelope_measurable b huM _).comp
      (measurable_const.mul measurable_id)) (fun t => envelope_range b u huR _ _) 0 1).const_mul K
  have hIsmall : (∫ t in (0 : ℝ)..1, f t) ≤ r^(k-2) := by
    refine (integral_envelope b hb₀ huP huM huR hA₀ ?_ _).trans
      (pow_le_pow_left₀ (div_nonneg hA₀ hB₀.le) hAr _)
    intro t
    exact gate_sum hρ₀ hρ₁.le hsep p t
  have hpow : r^(k-2) ≤ (r^3)⁻¹ * r^(k+1) := by
    have hh : r^((k-2)+3) ≤ r^(k+1) :=
      pow_le_pow_of_le_one hr₀.le hr₁ (by omega)
    rw [pow_add] at hh
    rw [mul_comm (r^3)⁻¹, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hr₀ _)).2 hh
  have hrpow : r^(k+1) = (↑(b^(k+1)) : ℝ)^(-1+ε) := by
    dsimp [r, B]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b), mul_comm (-1+ε),
      Real.rpow_natCast_mul (Nat.cast_nonneg b), Nat.cast_pow]
  change (∫ t in (0 : ℝ)..1, ‖∑ n ∈ S, chi n t‖^(2*(3*m))) ≤
    (r^3)⁻¹*K*(↑(b^(k+1)) : ℝ)^(-1+ε)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, K * f ((d : ℝ)*t) :=
      intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _) hright
        (fun t _ => hKP t)
    _ = K * ∫ t in (0 : ℝ)..1, f t := by
      rw [intervalIntegral.integral_const_mul, integral_rescale (envelope_periodic b huP _) hfInt hd]
    _ ≤ K * r^(k-2) := mul_le_mul_of_nonneg_left hIsmall (by dsimp [K]; positivity)
    _ ≤ K * ((r^3)⁻¹*r^(k+1)) := mul_le_mul_of_nonneg_left hpow (by dsimp [K]; positivity)
    _ = _ := by rw [hrpow]; ring

end Conjectures.Cuts.DigitMoment

theorem Conjectures.Cuts.Task5a1312f7a4c1411a90ba8b2a : (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * (↑x1 * x2)) * Complex.I); ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∀ x4 ⊆ Finset.range x2,       (3 : ℕ) ≤ x4.card →         have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) => {x8 ∈ Finset.range (x2 ^ (x7 + (1 : ℕ))) | (∀ x9 < x7 + (1 : ℕ), Nat.mod (x8 / x2 ^ x9) x2 ∈ x4) ∧ ∀ x9 < x7 + (1 : ℕ) - (1 : ℕ), Nat.mod (x8 / x2 ^ x9) x2 ≠ Nat.mod (x8 / x2 ^ (x9 + (1 : ℕ))) x2};         ∀ (x8 : ℝ), (0 : ℝ) < x8 → x8 < (1 : ℝ) → ∃ (x11 : ℕ), (0 : ℕ) < x11 ∧ ∃ (x12 : ℝ), (0 : ℝ) < x12 ∧ ∀ (x13 : ℕ), ∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖∑ x15 ∈ x7 x13, x1 x15 x14‖ ^ ((2 : ℕ) * x11) ≤ x12 * ↑(x7 x13).card ^ ((2 : ℕ) * x11) * ↑(x2 ^ (x13 + (1 : ℕ))) ^ ((-1 : ℝ) + x8)) := by
  intro _ b hb D hDb hD _ ε hε₀ hε₁
  exact Conjectures.Cuts.DigitMoment.main b hb D hDb hD ε hε₀ hε₁
