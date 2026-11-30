import Conjectures.Goldbach.EstermannAlmostAllPolylog

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.BulkCircle
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.GoldbachMajorArc

namespace Conjectures.Cuts.Taskbf9f5c29a2775b5abd91042c_aux

noncomputable section

-- Extend the Fourier coefficient calculation from EstermannAlmostAllPolylog to
-- record the whole convolution, including coefficients that are small but positive.

private lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private theorem convolution_coefficient (w : ℕ → ℝ) (n Y : ℕ) :
    (∫ t in (0 : ℝ)..1, (∑ k ∈ Finset.range (Y+1), (w k : ℂ)*phase ((k : ℝ)*t))^2 * phase (-(n:ℝ)*t)) =
      ∑ k ∈ Finset.range (Y+1), ∑ j ∈ Finset.range (Y+1),
        if k + j = n then ((w k * w j : ℝ) : ℂ) else 0 := by
  let I := Finset.range (Y+1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * phase (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, phase]; fun_prop
  have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t)) ^ 2 * phase (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      BulkCircle.phase_add, BulkCircle.phase_add]
    ring
  change (∫ t in (0:ℝ)..1, (∑ k ∈ I, (w k : ℂ) * phase ((k : ℝ) * t))^2 * phase (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
  by_cases heq : k + j = n
  · have h : (k : ℤ) + j - n = 0 := by omega
    simp [heq, h]
  · have h : (k : ℤ) + j - n ≠ 0 := by omega
    simp [heq, h]

private theorem fullIntegral_re_le_rep {x L D n : ℕ} (hux : L+D+1≤x)
    (win : ∀ k : ℕ, L<k → k≤L+D+1 → k∈band x) :
    (∫ t in (0:ℝ)..1, integrand L D n t).re ≤ rep x n := by
  unfold integrand
  simp_rw [as_mask _ _ _ hux]
  rw [convolution_coefficient]
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re]
  unfold rep
  have hsub : (band x).filter (fun p => n-p ∈ band x ∧ p≤n) ⊆ range (x+1) :=
    (filter_subset _ _).trans (filter_subset _ _)
  have eq :
      ((range (x+1)).filter (fun p => p ∈ (band x).filter (fun p => n-p ∈ band x ∧ p≤n))) =
        (band x).filter (fun p => n-p ∈ band x ∧ p≤n) := by
    ext p
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨hsub hp, hp⟩⟩
  rw [← eq, sum_filter]
  apply sum_le_sum
  intro k _
  by_cases hkj : k ≤ n ∧ n - k ∈ range (x + 1)
  · rw [Finset.sum_eq_single (n-k)]
    · rw [ite_eq_left (by omega : k + (n-k) = n)]
      by_cases hk : L < k ∧ k ≤ L + D + 1
      · by_cases hj : L < n - k ∧ n - k ≤ L + D + 1
        · have hp : k ∈ (band x).filter (fun p => n-p ∈ band x ∧ p≤n) :=
            mem_filter.mpr ⟨win k hk.1 hk.2, win (n-k) hj.1 hj.2, hkj.1⟩
          simp [ww, hk, hj, hp]
        · simp only [ww, ite_eq_right hj, mul_zero]
          split <;> simp [mul_nonneg (pw_nonneg _) (pw_nonneg _)]
      · simp only [ww, ite_eq_right hk, zero_mul]
        split <;> simp [mul_nonneg (pw_nonneg _) (pw_nonneg _)]
    · intro j hj hne
      exact ite_eq_right (by omega)
    · intro hn
      exact (hn hkj.2).elim
  · have hz : (∑ j ∈ range (x+1), if k+j=n then ww L D k * ww L D j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      refine ite_eq_right ?_
      intro h
      have he : n-k=j := by omega
      exact hkj ⟨by omega, he.symm ▸ hj⟩
    rw [hz]
    split <;> simp [mul_nonneg (pw_nonneg _) (pw_nonneg _)]

private def thin (x : ℕ) := (target x).filter (fun n => rep x n ≤ (length x : ℝ) / 576)

set_option maxHeartbeats 600000 in
private theorem masked_thin_count {x L M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L+length x+1≤x) (win : ∀ k : ℕ, L<k → k≤L+length x+1 → k∈band x)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ thin x, (length x:ℝ)/288 ≤
      (∫ t in (0:ℝ)..1, A.indicator (integrand L (length x) n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S L (length x) t‖ ≤ T) :
    (((Ico (M-H) M) ∩ thin x).card:ℝ)*((length x:ℝ)/576)^2 ≤ T^2*((x+1:ℝ)*(Real.log x)^2) := by
  let D := length x
  let B := (Ico (M-H) M) ∩ thin x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t
  have hsub : B ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈B) : ((D:ℝ)/576)^2 ≤ ‖minor n‖^2 := by
    have hsmall : rep x n ≤ (D:ℝ)/576 := (mem_filter.mp (mem_inter.mp hn).2).2
    have hfull := (fullIntegral_re_le_rep hux win (n:=n)).trans hsmall
    have hcont : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split hA
      (hcont.intervalIntegrable 0 1)
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re] at hRe
    change _ + (minor n).re = _ at hRe
    apply pow_le_pow_left₀ (by positivity)
    have hbound : (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re :=
      hmajor n hn
    linarith only [hbound, hfull, hRe, (abs_le.mp (Complex.abs_re_le_norm (minor n))).1]
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    let F (t : ℝ) := ∑ k ∈ range (x+1), (ww L D k : ℂ) * phase ((k : ℝ)*t)
    have hS (t : ℝ) : S L D t = F t := as_mask x L D hux t
    have hF (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hAt : t ∉ A) : ‖F t‖ ≤ T := by
      rw [← hS]
      exact hminor t ht hAt
    have hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A →
        ‖∑ k ∈ range (x+1), (ww L D k : ℂ) *
          Complex.exp (↑((2 * Real.pi * ((k : ℝ) * t) : ℝ)) * Complex.I)‖ ≤ T := by
      intro t ht hAt
      simpa only [F, phase] using hF t ht hAt
    have h := WindowBessel.minorFourthMoment x M (ww L D) A T hA hT hF'
    change (∑ n ∈ range M, ‖(∫ t in (0:ℝ)..1,
      Aᶜ.indicator (fun t => (F t)^2 * phase (-(n:ℝ)*t)) t)‖^2) ≤
      T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 at h
    simp only [← hS, minor] at h ⊢
    exact h
  calc
    _ = ∑ _n ∈ B, ((D:ℝ)/576)^2 := by simp [B, D]
    _ ≤ ∑ n ∈ B, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))


private theorem thin_window_geometry {e x M : ℕ} (hx : 100≤x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ thin x).Nonempty) :
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    (∀ k : ℕ, start x M<k → k ≤ start x M+length x+1 → k∈band x) ∧
    ∀ n∈(Ico (M-block e x) M) ∩ thin x, ∃ m : ℕ, n=m+2*(start x M+1) ∧
      m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start,length] at *
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k h1 h2
    simp only [band,mem_filter,mem_range]; omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n-2*((M-x/32+1)/2-1+1),?_,?_,?_⟩ <;> omega


private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/576)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*36864^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/36864)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/36864 ≤ d/576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (36864:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 36864^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 36864^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 36864^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

private def thinBoundC (e : ℕ) : ℝ := 2*36864^2*((2:ℝ)^(e+11))^2

private theorem thin_fixed_block (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block e x) M) ∩ thin x).card:ℝ)) ≤ thinBoundC e*x/(Real.log x)^(2*e+18) := by
  filter_upwards [eventually_grid e, eventually_major (2*e+36) (by omega), minor_window e,
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M-block e x) M) ∩ thin x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds e x hgrid
    let L := start x M
    let D := length x
    let Q := cut e x
    obtain ⟨hl,hux,hxL,win,freq⟩ := thin_window_geometry hx100 hsmall hT
    have hD : 0<D := by omega
    have hDL : D≤L := by dsimp [D,length,L] at *; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) :
        (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D:ℝ) ≤ (block e x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block e x+1+m by omega)
      apply hmaj L D n m hxD hl hux heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block e x+1) (by positivity)).trans hshort
    have hm := masked_thin_count (A:=A) hux win (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^(e+11)*x/(Real.log x)^(e+10)) hmajor (hmin L D hxL hD hDL hux)
    exact count_algebra e x D _ _ _ hxR hlog (Nat.cast_nonneg _) (by exact_mod_cast hxD) hm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold thinBoundC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem band_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((thin x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+18)*thinBoundC e, by unfold thinBoundC; positivity, ?_⟩
  filter_upwards [thin_fixed_block e, eventually_grid e, eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,hHx,_,hnum,_,_,_⟩ := grid_bounds e x hg
  have hI : (Ico x (2*x)).filter (fun n => n∈thin x) = thin x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; have hg := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hn⟩
  have short (M : ℕ) : (Ico (M-block e x) M).filter (fun n => n∈thin x) = (Ico (M-block e x) M) ∩ thin x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈thin x) hH hHx
    (thinBoundC e*x/(Real.log x)^(2*e+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block e x+1:ℕ):ℝ) ≤ (3000000*4^(e+18))*(Real.log x)^(e+18) := by
    have hnum' : ((x/block e x+1:ℕ):ℝ) ≤ 3000000*(root e x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*e+18) = (Real.log x)^e * (Real.log x)^(e+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((thin x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18) ≤
      (3000000*4^(e+18)*thinBoundC e) * x * (Real.log x)^(e+18) := by
    calc ((thin x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18)
        = ((thin x).card:ℝ) * (Real.log x)^(2*e+18) := by rw [hsplit]; ring
      _ ≤ (((x/block e x+1:ℕ):ℝ) * (thinBoundC e*x/(Real.log x)^(2*e+18))) * (Real.log x)^(2*e+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block e x+1:ℕ):ℝ) * (thinBoundC e*x) := by
          have hne : (Real.log x)^(2*e+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000*4^(e+18))*(Real.log x)^(e+18)) * (thinBoundC e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold thinBoundC; positivity)
      _ = (3000000*4^(e+18)*thinBoundC e) * x * (Real.log x)^(e+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos


open Cover (xseq xseq_succ xseq_step xseq_ratio cover_aux)

private theorem fixedScales {X j : ℕ} (hX : 15 * 2 ^ 12 ≤ X) (hj : j ≤ 12) :
    (X : ℝ) / (2 : ℝ) ^ j ≤ xseq X j ∧ (xseq X j : ℝ) ≤ (14 / 15 : ℝ) ^ j * X := by
  induction j with
  | zero => simp [xseq]
  | succ j ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hstep : 13 * (xseq X j : ℝ) + 1 ≤ 15 * (xseq X (j+1) : ℝ) := by
      exact_mod_cast xseq_step X j
    have hpow : (2:ℝ)^j ≤ 2^12 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlarge : (15 : ℝ) * 2 ^ 12 ≤ X := by exact_mod_cast hX
    have hcalc : (15 : ℝ) * 2 ^ j ≤ (X : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hlarge
    have hj15 : 15 ≤ xseq X j := by
      have h : (15 : ℝ) ≤ xseq X j := ((le_div_iff₀ (by positivity)).mpr hcalc).trans hl
      exact_mod_cast h
    constructor
    · calc
        _ = (X : ℝ) / (2:ℝ)^j / 2 := by rw [pow_succ, div_div]
        _ ≤ (xseq X j : ℝ) / 2 := div_le_div_of_nonneg_right hl (by norm_num)
        _ ≤ _ := by linarith only [hstep, Nat.cast_nonneg (α:=ℝ) (xseq X j)]
    · calc
        _ ≤ (14 / 15 : ℝ) * (xseq X j : ℝ) := xseq_ratio X j hj15
        _ ≤ (14 / 15 : ℝ) * ((14 / 15 : ℝ)^j * X) := mul_le_mul_of_nonneg_left hu (by norm_num)
        _ = _ := by rw [pow_succ]; ring

private theorem fixedScaleCover {X n : ℕ} (hX : 15 * 2 ^ 12 ≤ X)
    (hn : n ∈ Ioc (X/2) X) (he : Even n) :
    ∃ j ≤ 12, n ∈ target (xseq X j) := by
  have hup := (fixedScales hX (le_refl 12)).2
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hbound : (13 : ℝ) * (xseq X 12 : ℝ) ≤ 6 * (X : ℝ) := by
    calc
      _ ≤ 13 * ((14 / 15 : ℝ)^12 * X) := mul_le_mul_of_nonneg_left hup (by norm_num)
      _ = (13 * (14 / 15 : ℝ)^12) * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hX0
  have hb : 13 * xseq X 12 ≤ 6 * X := by exact_mod_cast hbound
  obtain ⟨hnl,hnu⟩ := mem_Ioc.mp hn
  obtain ⟨j, hj, hl, hu⟩ := cover_aux X n (by omega) 12 (by omega)
  exact ⟨j,hj,mem_filter.mpr ⟨mem_range.mpr (by omega),he,hl,hu⟩⟩

private def pairSet (n : ℕ) := (range (n + 1)).filter (fun p => p.Prime ∧ (n-p).Prime)

private theorem band_rep_le_pair_count {X x n : ℕ} (hn : n ≤ X) :
    rep x n ≤ (pairSet n).card * (Real.log (X : ℝ)) ^ 2 := by
  let R := (band x).filter (fun p => n-p ∈ band x ∧ p≤n)
  have hrange : R ⊆ range (n+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2.2)
  have h₀ := Real.log_natCast_nonneg X
  calc
    _ ≤ ∑ p ∈ range (n+1), primeWeight p * primeWeight (n-p) :=
      sum_le_sum_of_subset_of_nonneg hrange (fun _ _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _))
    _ ≤ ∑ p ∈ range (n+1), if p.Prime ∧ (n-p).Prime then (Real.log (X : ℝ))^2 else 0 := by
      apply sum_le_sum
      intro p hp
      by_cases hpr : p.Prime ∧ (n-p).Prime
      · rw [ite_eq_left hpr, primeWeight, ite_eq_left hpr.1, primeWeight, ite_eq_left hpr.2]
        have h₁ : p ≤ X := (Nat.le_of_lt_succ (mem_range.mp hp)).trans hn
        have h₂ : n-p ≤ X := (Nat.sub_le _ _).trans hn
        rw [pow_two]
        exact mul_le_mul
          (Real.log_le_log (by exact_mod_cast hpr.1.pos) (by exact_mod_cast h₁))
          (Real.log_le_log (by exact_mod_cast hpr.2.pos) (by exact_mod_cast h₂))
          (Real.log_natCast_nonneg _) h₀
      · rw [ite_eq_right hpr]
        push Not at hpr
        by_cases hp' : p.Prime
        · simp [primeWeight, hp', hpr hp']
        · simp [primeWeight, hp']
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

theorem dyadic_pair_count_strong :
    ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let B := (Ioc (X/2) X).filter (fun n =>
        Even n ∧ ((pairSet n).card : ℝ) < (X : ℝ) / (100000 * (Real.log (X : ℝ))^2))
      (B.card : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ) / 3 := by
  intro A
  have he : A ≤ A+1 := by omega
  obtain ⟨C, hC, hband⟩ := band_bound (A+1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hband
  have hlog : ∀ᶠ X : ℕ in atTop,
      max 100000 (39 * C * 2^(A+1)) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [hlog, eventually_ge_atTop (max (15 * 2^12) (2^12 * N) : ℕ)]
    with X hL hX
  intro B
  let L := Real.log (X : ℝ)
  have hLlarge : 100000 ≤ L := (le_max_left _ _).trans hL
  have hbudget : 39 * C * 2^(A+1) ≤ L := (le_max_right _ _).trans hL
  have hL₀ : 0 < L := by linarith
  have hX₀ : (0 : ℝ) < X := by
    exact_mod_cast (show 0 < X from lt_of_lt_of_le (by decide) ((le_max_left _ _).trans hX))
  let scales := (range 13).filter (fun j => 2*X ≤ 5*xseq X j)
  have hsX : 15 * 2^12 ≤ X := (le_max_left _ _).trans hX
  have hsub : B ⊆ scales.biUnion (fun j => thin (xseq X j)) := by
    intro n hn
    obtain ⟨hnI, hEven, hnSmall⟩ := mem_filter.mp hn
    obtain ⟨j,hj,hTarget⟩ := fixedScaleCover hsX hnI hEven
    let x := xseq X j
    have hnx := (mem_filter.mp hTarget).2.2.2
    change 4*n ≤ 5*x at hnx
    have hxR : (2:ℝ)*X/5 ≤ x := by
      have hh : (2:ℝ)*X ≤ 5*(x:ℝ) := by exact_mod_cast (show 2*X ≤ 5*x by
        have := (mem_Ioc.mp hnI).1
        omega)
      linarith
    have hx32 : 64 ≤ x := by
      have hXmin : (15 * 2^12 : ℝ) ≤ X := by exact_mod_cast hsX
      exact_mod_cast (show (64 : ℝ) ≤ x by linarith)
    have hlen : (x : ℝ) ≤ 64 * (length x : ℝ) := by
      exact_mod_cast (show x ≤ 64*length x by dsimp [length]; omega)
    have hnorm : rep x n ≤ (X : ℝ) / 100000 := by
      have hh := band_rep_le_pair_count (x:=x) (mem_Ioc.mp hnI).2
      refine hh.trans ?_
      calc
        _ ≤ ((X : ℝ) / (100000 * L^2)) * L^2 :=
          mul_le_mul_of_nonneg_right hnSmall.le (sq_nonneg _)
        _ = _ := by field_simp
    have hsmall : rep x n ≤ (length x : ℝ)/576 :=
      hnorm.trans (by linarith)
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),by
      have := (mem_Ioc.mp hnI).1
      omega⟩,mem_filter.mpr ⟨hTarget,hsmall⟩⟩
  have hind (j : ℕ) (hj : j ∈ scales) :
      ((thin (xseq X j)).card : ℝ) * L^(A+1) ≤ C * 2^(A+1) * X := by
    let x := xseq X j
    have hj' : j ≤ 12 := by have := mem_range.mp (mem_filter.mp hj).1; omega
    have hlow := (fixedScales hsX hj').1
    have hu := (fixedScales hsX hj').2
    have hn : N ≤ x := by
      have hp : (2 : ℝ)^j ≤ 2^12 := pow_le_pow_right₀ (by norm_num) hj'
      have hNX := (le_max_right (15 * 2^12) _).trans hX
      have hNX' : (2:ℝ)^12 * N ≤ X := by exact_mod_cast hNX
      have hl : (N:ℝ) * (2:ℝ)^j ≤ X := by
        calc
          _ ≤ N * (2:ℝ)^12 := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
          _ ≤ _ := by simpa [mul_comm] using hNX'
      exact_mod_cast (((le_div_iff₀ (by positivity)).mpr hl).trans hlow)
    have hxle : (x:ℝ) ≤ X := hu.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 14/15) (by norm_num : (14/15:ℝ) ≤ 1)) hX₀.le)
    have hxlo : (2:ℝ) * X ≤ 5 * x := by exact_mod_cast (mem_filter.mp hj).2
    have hx0 : (0:ℝ) < x := by linarith
    have hlogs : L ≤ 2 * Real.log (x : ℝ) := by
      have heq : (x:ℝ) ^ 2 ≥ X := by
        have hXmin : (15 * 2^12 : ℝ) ≤ X := by exact_mod_cast hsX
        have hx3 : (3 : ℝ) ≤ x := by linarith
        nlinarith only [hxlo, hx3, mul_nonneg (show 0 ≤ (x:ℝ) - 3 by linarith) hx0.le]
      have hh := Real.log_le_log hX₀ heq
      rw [Real.log_pow, Nat.cast_ofNat] at hh
      exact hh
    have hbig := hN x hn
    have hpow := pow_le_pow_left₀ hL₀.le hlogs (A+1)
    calc
      _ ≤ ((thin x).card : ℝ) * (2*Real.log (x:ℝ))^(A+1) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = 2^(A+1) * (((thin x).card : ℝ) * (Real.log (x:ℝ))^(A+1)) := by rw [mul_pow]; ring
      _ ≤ 2^(A+1) * (C * x) := mul_le_mul_of_nonneg_left hbig (by positivity)
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hxle (show 0 ≤ C * 2^(A+1) by positivity)
        linarith only [hm]
  have hscales : scales.card ≤ 13 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have hc : B.card ≤ ∑ j ∈ scales, (thin (xseq X j)).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcR : (B.card : ℝ) ≤ ∑ j ∈ scales, ((thin (xseq X j)).card : ℝ) := by exact_mod_cast hc
  have htotal : (B.card : ℝ) * L^(A+1) ≤ 13 * (C * 2^(A+1) * X) := by
    calc
      _ ≤ (∑ j ∈ scales, ((thin (xseq X j)).card : ℝ)) * L^(A+1) :=
        mul_le_mul_of_nonneg_right hcR (by positivity)
      _ = ∑ j ∈ scales, ((thin (xseq X j)).card : ℝ) * L^(A+1) := by rw [sum_mul]
      _ ≤ ∑ _j ∈ scales, C*2^(A+1)*X := sum_le_sum hind
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hscales) (by positivity)
  rw [pow_succ, ← mul_assoc] at htotal
  apply le_of_mul_le_mul_right _ hL₀
  calc
    _ ≤ 13 * (C * 2^(A+1) * X) := htotal
    _ ≤ ((X:ℝ)/3) * L := by
      have hb := mul_le_mul_of_nonneg_right hbudget (show (0:ℝ) ≤ (X:ℝ)/3 by positivity)
      linarith only [hb]


theorem dyadic_pair_count :
    ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let B := (Ioc (X/2) X).filter (fun n =>
        Even n ∧ ((pairSet n).card : ℝ) < (X : ℝ) / (Real.log (X : ℝ))^3)
      (B.card : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ) / 3 := by
  intro A
  obtain ⟨N,hN⟩ := dyadic_pair_count_strong A
  have hlarge : ∀ᶠ X : ℕ in atTop, 100000 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hlarge
  refine ⟨max N M, ?_⟩
  intro X hX B
  let L := Real.log (X : ℝ)
  let C := (Ioc (X/2) X).filter (fun n =>
    Even n ∧ ((pairSet n).card : ℝ) < (X : ℝ) / (100000 * L^2))
  have hL : 100000 ≤ L := hM X ((le_max_right _ _).trans hX)
  have hL₀ : 0 < L := by linarith
  have hden : 100000 * L^2 ≤ L^3 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
    exact (mul_le_mul_of_nonneg_right hL (sq_nonneg L)).trans_eq (mul_comm _ _)
  have hsub : B ⊆ C := by
    intro n hn
    obtain ⟨hnI, he, hbad⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnI, he, hbad.trans_le
      (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hden)⟩
  have hcard : (B.card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hsub
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg hL₀.le A)).trans
    (hN X ((le_max_left _ _).trans hX))

end

end Conjectures.Cuts.Taskbf9f5c29a2775b5abd91042c_aux

open Conjectures.Cuts.Taskbf9f5c29a2775b5abd91042c_aux

theorem Conjectures.Cuts.Taskbf9f5c29a2775b5abd91042c : (∀ (x1 : ℕ),   ∃ (x2 : ℕ),     ∀ x3 ≥ x2,       have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)};       ↑{x6 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 | (6 : ℕ) ∣ x6 ∧ ↑(x5 x6).card < ↑x3 / Real.log ↑x3 ^ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ ↑x3 / (3 : ℝ)) := by
  intro A
  obtain ⟨N, hN⟩ := dyadic_pair_count A
  refine ⟨N, ?_⟩
  intro X hX P
  let I := Finset.Ioc (X / 2) X
  let B := I.filter (fun n => 6 ∣ n ∧
    ((P n).card : ℝ) < (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
  let E := I.filter (fun n => Even n ∧
    ((pairSet n).card : ℝ) < (X : ℝ) / (Real.log (X : ℝ)) ^ 3)
  change (B.card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 3
  have hsub : B ⊆ E := by
    intro n hn
    obtain ⟨hnI, hd, hsmall⟩ := mem_filter.mp hn
    have hEven : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) hd)
    exact mem_filter.mpr ⟨hnI, hEven, hsmall⟩
  have hcard : (B.card : ℝ) ≤ E.card := by exact_mod_cast card_le_card hsub
  exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg (Real.log_natCast_nonneg X) A)).trans
    (hN X hX)
