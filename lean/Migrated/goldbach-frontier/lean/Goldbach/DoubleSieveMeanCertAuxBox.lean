import Goldbach.DoubleSieveMeanCertAuxDensity

/-! Double sieve, module C: the midpoint rule on one box of cells of width `1/300`.  Parameterized
copy of `SieveRange4MeanCertAuxBox` (`1001 → 300`, `143 → 40`, residual range `[127/300, 1]`; the cell
lower bound `2/15 ≤ b/300` is an equality at `b = 40`).  Constants: `|f| ≤ 15/2`, `|f'| ≤ 18`,
`|d/m + f/m²| ≤ 135 + 3375/8 ≤ 557` for `m ≥ 2/15`, Taylor remainder `(80 + 557)/a ≤ 650/a`, hence the
midpoint constant `1300/(24·300²) = dsBoxRemainder`. -/

namespace Goldbach.DoubleSieveMeanCert

open Set MeasureTheory
open scoped Interval
open Goldbach.SieveRange3MeanCert (midpoint_of_linear_error)

noncomputable section

def cellLeft (b : ℕ) : ℝ := (b : ℝ)/300
def cellRight (b : ℕ) : ℝ := ((b : ℝ)+1)/300
def cellCenter (b : ℕ) : ℝ := (cellLeft b + cellRight b)/2

def centerSum : List ℕ → ℝ
  | [] => 0
  | b::bs => cellCenter b + centerSum bs

def upperSum : List ℕ → ℝ
  | [] => 0
  | b::bs => cellRight b + upperSum bs

def midWeight : List ℕ → ℝ
  | [] => 1
  | b::bs => (2/(2*(b : ℝ)+1)) * midWeight bs

lemma centerSum_eq (b : List ℕ) : centerSum b = (2*(b.sum : ℝ)+(b.length : ℝ))/600 := by
  induction b with
  | nil => norm_num [centerSum]
  | cons v b ih =>
    simp only [centerSum, ih, cellCenter, cellLeft, cellRight, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_succ]
    ring

lemma upperSum_eq (b : List ℕ) : upperSum b = ((b.sum : ℝ)+(b.length : ℝ))/300 := by
  induction b with
  | nil => norm_num [upperSum]
  | cons v b ih =>
    simp only [upperSum, ih, cellRight, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    ring

lemma box_prod_pos {b : List ℕ} (hb : ∀ v ∈ b, 40 ≤ v) : 0 < b.prod :=
  List.prod_pos fun v hv => by have := hb v hv; omega

lemma midWeight_bounds {b : List ℕ} (hb : ∀ v ∈ b, 40 ≤ v) :
    0 ≤ midWeight b ∧ midWeight b ≤ 1/(b.prod : ℝ) := by
  induction b with
  | nil => norm_num [midWeight]
  | cons v b ih =>
    have hv : (0 : ℝ) < v := Nat.cast_pos.mpr (by have := hb v (by simp); omega)
    have htail (w : ℕ) (hw : w ∈ b) : 40 ≤ w := hb w (by simp [hw])
    have hv' : (0 : ℝ) < 2*v+1 := by positivity
    have ⟨h₀, h₁⟩ := ih htail
    have hu : (2/(2*(v : ℝ)+1)) ≤ 1/(v : ℝ) := by
      rw [div_le_div_iff₀ hv' hv]
      linarith
    refine ⟨mul_nonneg (by positivity) h₀, ?_⟩
    calc
      midWeight (v::b) ≤ (1/(v : ℝ)) * (1/(b.prod : ℝ)) :=
        mul_le_mul hu h₁ h₀ (by positivity)
      _ = _ := by simp only [List.prod_cons, Nat.cast_mul, div_mul_div_comm, one_mul]

private lemma center_bounds (b : List ℕ) : 0 ≤ centerSum b ∧ centerSum b ≤ upperSum b := by
  induction b with
  | nil => simp [centerSum, upperSum]
  | cons v b ih =>
    have hv : 0 ≤ cellCenter v := by unfold cellCenter cellLeft cellRight; positivity
    have hv' : cellCenter v ≤ cellRight v := by unfold cellCenter cellLeft cellRight; linarith
    exact ⟨add_nonneg hv ih.1, add_le_add hv' ih.2⟩

private lemma cellLeft_pos {v : ℕ} (hv : 40 ≤ v) : 0 < cellLeft v :=
  div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)

private lemma cell_width (v : ℕ) : cellRight v - cellLeft v = 1/300 := by
  unfold cellRight cellLeft
  ring

private lemma cell_order (v : ℕ) : cellLeft v ≤ cellRight v := by
  linarith only [cell_width v]

private lemma shift_mem {b : ℕ} {bs : List ℕ} {s u : ℝ}
    (hs : s ∈ Icc (residualLo + upperSum (b::bs)) 1) (hu : u ∈ Icc (cellLeft b) (cellRight b)) :
    s-u ∈ Icc (residualLo + upperSum bs) 1 := by
  have hs₀ : residualLo + (cellRight b + upperSum bs) ≤ s := hs.1
  have hu₀ : 0 ≤ u := (by unfold cellLeft; positivity : 0 ≤ cellLeft b).trans hu.1
  exact ⟨by linarith only [hs₀, hu.2], sub_le_self _ hu₀ |>.trans hs.2⟩

private lemma shift_div_continuous {g : ℝ → ℝ} {a b s l : ℝ} (ha : 0 < a)
    (hg : ContinuousOn g (Icc l 1)) (hdom : MapsTo (fun u => s-u) (Icc a b) (Icc l 1)) :
    ContinuousOn (fun u => g (s-u) / u) (Icc a b) :=
  (hg.comp (continuous_const.sub continuous_id).continuousOn hdom).div continuousOn_id
    (fun _ hu => (ha.trans_le hu.1).ne')

private lemma density_continuous_residual (h : ds_delay) : ContinuousOn dsF (Icc residualLo 1) :=
  (density_continuous h).mono (Icc_subset_Icc (by norm_num [residualLo, dsTheta]) le_rfl)

private lemma intBox_lip (h : ds_delay) (b : List ℕ) (hb : ∀ v ∈ b, 40 ≤ v) :
    LipschitzOnWith 18 (dsIntBox dsF b) (Icc (residualLo + upperSum b) 1) := by
  induction b with
  | nil =>
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    change s ∈ Icc (residualLo + 0) 1 at hs
    change t ∈ Icc (residualLo + 0) 1 at ht
    rw [add_zero] at hs ht
    exact residual_lip h hs ht
  | cons v b ih =>
    have hv := hb v (by simp)
    have hv₀ := cellLeft_pos hv
    have htail := ih (fun w hw => hb w (by simp [hw]))
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq]
    simp only [dsIntBox]
    have hS : ContinuousOn (fun u => dsIntBox dsF b (s-u) / u) (Icc (cellLeft v) (cellRight v)) :=
      shift_div_continuous hv₀ htail.continuousOn (fun u hu => shift_mem hs hu)
    have hT : ContinuousOn (fun u => dsIntBox dsF b (t-u) / u) (Icc (cellLeft v) (cellRight v)) :=
      shift_div_continuous hv₀ htail.continuousOn (fun u hu => shift_mem ht hu)
    have hInterval (u : ℝ) (hu : u ∈ Icc (cellLeft v) (cellRight v)) :
        |dsIntBox dsF b (s-u)/u - dsIntBox dsF b (t-u)/u| ≤ (18*|s-t|)/(cellLeft v) := by
      have hu₀ := hv₀.trans_le hu.1
      have hbound := htail.dist_le_mul (s-u) (shift_mem hs hu) (t-u) (shift_mem ht hu)
      rw [Real.dist_eq, Real.dist_eq, show s-u-(t-u) = s-t by ring] at hbound
      rw [← sub_div, abs_div, abs_of_pos hu₀]
      exact (div_le_div_of_nonneg_right hbound hu₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) hv₀ hu.1)
    change |(∫ u in cellLeft v..cellRight v, dsIntBox dsF b (s-u)/u) -
      ∫ u in cellLeft v..cellRight v, dsIntBox dsF b (t-u)/u| ≤ 18*|s-t|
    calc
      _ ≤ (18*|s-t|)/(cellLeft v) * (cellRight v - cellLeft v) :=
        SieveRange2Buchstab.integral_sub_bound (cell_order v)
          (hS.intervalIntegrable_of_Icc (cell_order v)) (hT.intervalIntegrable_of_Icc (cell_order v)) hInterval
      _ = (18*|s-t|)/(v : ℝ) := by rw [cell_width, cellLeft]; ring
      _ ≤ 18*|s-t| := div_le_self (by positivity) (Nat.one_le_cast.mpr (by omega))

/-- The Taylor remainder for the reciprocal-weighted density is bounded by
`650/a` on a cell with left endpoint `a`. -/
private lemma cell_midpoint_error (h : ds_delay) {b : ℕ} (hb : 40 ≤ b) {s : ℝ}
    (hs : s ∈ Icc (residualLo + cellRight b) 1) :
    |(∫ u in cellLeft b..cellRight b, dsF (s-u)/u) - dsF (s-cellCenter b)*(2/(2*(b : ℝ)+1))| ≤
      dsBoxRemainder/(b : ℝ) := by
  let a := cellLeft b
  let c := cellRight b
  let m := cellCenter b
  let v := s-m
  let d := delaySlope v
  let f := dsF v
  have ha₀ : 0 < a := cellLeft_pos hb
  have hac : a ≤ c := cell_order b
  have hwidth : c-a = 1/300 := cell_width b
  have hm : m ∈ Icc a c := ⟨by change a ≤ (a+c)/2; linarith, by change (a+c)/2 ≤ c; linarith⟩
  have hm₀ := ha₀.trans_le hm.1
  have ha : 2/15 ≤ a := by
    have hb' : (40 : ℝ) ≤ b := Nat.cast_le.mpr hb
    dsimp [a, cellLeft]
    linarith only [hb']
  have hres (u : ℝ) (hu : u ∈ Icc a c) : s-u ∈ Icc residualLo 1 :=
    ⟨by linarith only [hs.1, hu.2], (sub_le_self _ (ha₀.le.trans hu.1)).trans hs.2⟩
  have hv := hres m hm
  have hd : |d| ≤ 18 := delay_slope_bound h (by norm_num [dsTheta, residualLo]) hv
    (by norm_num) (by norm_num [residualLo])
  have hf : |f| ≤ 15/2 := by
    have hf' := density_bounds h (s := v) ⟨(by norm_num [residualLo, dsTheta] : dsTheta ≤ residualLo).trans hv.1, hv.2⟩
    rw [abs_of_nonneg hf'.1]
    exact hf'.2
  have hB : |d/m + f/m^2| ≤ 557 := by
    have h₁ : |d|/m ≤ 135 := (div_le_iff₀ hm₀).2 (hd.trans (by linarith only [ha.trans hm.1]))
    have hmsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/15) (ha.trans hm.1) 2
    have h₂ : |f|/m^2 ≤ 3375/8 :=
      (div_le_iff₀ (sq_pos_of_pos hm₀)).2 (hf.trans (by linarith only [hmsq]))
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hm₀, abs_of_nonneg (sq_nonneg m)]
    linarith only [h₁, h₂]
  have hg : ContinuousOn (fun u => dsF (s-u)/u) (Icc a c) :=
    shift_div_continuous ha₀ (density_continuous_residual h) hres
  have hTaylor (u : ℝ) (hu : u ∈ Icc a c) :
      |dsF (s-u)/u - f/m - (u-m)*(-d/m-f/m^2)| ≤ (1300/a)/2*(u-m)^2 := by
    have hu₀ := ha₀.trans_le hu.1
    have hdiff : s-u - (s-m) = -(u-m) := by ring
    have h₁ : |dsF (s-u)-f+(u-m)*d| ≤ 80*(u-m)^2 := by
      simpa only [v, hdiff, neg_sq, neg_mul, sub_neg_eq_add, f, d] using residual_linear_error h hv (hres u hu)
    rw [show dsF (s-u)/u - f/m - (u-m)*(-d/m-f/m^2) =
        ((dsF (s-u)-f+(u-m)*d) + (u-m)^2*(d/m+f/m^2))/u by
      field_simp [hu₀.ne', hm₀.ne']
      ring, abs_div, abs_of_pos hu₀]
    calc
      _ ≤ (80*(u-m)^2 + (u-m)^2*557)/u := by
        apply div_le_div_of_nonneg_right _ hu₀.le
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u-m))]
        exact add_le_add h₁ (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
      _ ≤ (80*(u-m)^2 + (u-m)^2*557)/a := div_le_div_of_nonneg_left (by positivity) ha₀ hu.1
      _ ≤ (650*(u-m)^2)/a := div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (u-m)]) ha₀.le
      _ = _ := by ring
  have hMid := midpoint_of_linear_error (K := 1300/a) hac hg hTaylor
  have hval : (c-a) * (f/m) = f * (2/(2*(b : ℝ)+1)) := by
    rw [hwidth]
    have hb₀ : (2*(b : ℝ)+1) ≠ 0 := (by positivity : 0 < 2*(b : ℝ)+1).ne'
    have hm' : m = (2*(b : ℝ)+1)/600 := by dsimp [m, cellCenter, cellLeft, cellRight]; ring
    rw [hm']
    field_simp [hb₀]
    ring
  change |(∫ u in a..c, dsF (s-u)/u) - f*(2/(2*(b : ℝ)+1))| ≤ _
  change |(∫ u in a..c, dsF (s-u)/u) - (c-a)*(f/m)| ≤ _ at hMid
  rw [hval, hwidth] at hMid
  exact hMid.trans_eq (by unfold dsBoxRemainder; dsimp [a, cellLeft]; ring)

/-- Replacing the integral operators by their midpoint evaluations gives one
remainder per coordinate, weighted by the product of the inverse left endpoints. -/
lemma box_midpoint_error (h : ds_delay) (b : List ℕ) (hb : ∀ v ∈ b, 40 ≤ v) {s : ℝ}
    (hs : s ∈ Icc (residualLo + upperSum b) 1) :
    |dsIntBox dsF b s - dsF (s-centerSum b) * midWeight b| ≤ dsBoxRemainder*(b.length : ℝ)/(b.prod : ℝ) := by
  induction b generalizing s with
  | nil => simp [dsIntBox, centerSum, midWeight]
  | cons v b ih =>
    have hv := hb v (by simp)
    have hv₀ := cellLeft_pos hv
    have hb' (w : ℕ) (hw : w ∈ b) : 40 ≤ w := hb w (by simp [hw])
    have hprod : (0 : ℝ) < (b.prod : ℝ) := Nat.cast_pos.mpr (box_prod_pos hb')
    have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
    have hP := midWeight_bounds hb'
    have hC := center_bounds b
    let a := cellLeft v
    let c := cellRight v
    let P := midWeight b
    let r := s-centerSum b
    let J (u : ℝ) := dsIntBox dsF b (s-u)/u
    let F (u : ℝ) := dsF (r-u)/u
    have hr : r ∈ Icc (residualLo + c) 1 := by
      have hs' : residualLo + (c + upperSum b) ≤ s := hs.1
      exact ⟨by dsimp only [r]; linarith only [hs', hC.2], by dsimp only [r]; linarith only [hs.2, hC.1]⟩
    have hJ : ContinuousOn J (Icc a c) := shift_div_continuous hv₀
      (intBox_lip h b hb').continuousOn (fun _ hu => shift_mem hs hu)
    have hF : ContinuousOn F (Icc a c) := shift_div_continuous hv₀ (density_continuous_residual h) (fun u hu =>
      ⟨by linarith only [hr.1, hu.2], (sub_le_self _ (hv₀.le.trans hu.1)).trans hr.2⟩)
    have hI : |(∫ u in a..c, J u) - ∫ u in a..c, P * F u| ≤ (dsBoxRemainder*(b.length : ℝ)/(b.prod : ℝ))/(v : ℝ) := by
      calc
        _ ≤ ((dsBoxRemainder*(b.length : ℝ)/(b.prod : ℝ))/a)*(c-a) := by
          refine SieveRange2Buchstab.integral_sub_bound (cell_order v) (hJ.intervalIntegrable_of_Icc (cell_order v))
            ((continuousOn_const.mul hF).intervalIntegrable_of_Icc (cell_order v)) ?_
          intro u hu
          have hu₀ := hv₀.trans_le hu.1
          rw [show J u - P * F u = (dsIntBox dsF b (s-u) - dsF (s-u-centerSum b)*P)/u by
            dsimp only [J,F,r]
            rw [show s-centerSum b-u = s-u-centerSum b by ring]
            ring, abs_div, abs_of_pos hu₀]
          exact (div_le_div_of_nonneg_right (ih hb' (shift_mem hs hu)) hu₀.le).trans
            (div_le_div_of_nonneg_left (by unfold dsBoxRemainder; positivity) hv₀ hu.1)
        _ = _ := by rw [cell_width]; dsimp only [a, cellLeft]; ring
    have hQ : |(∫ u in a..c, P*F u) - dsF (r-cellCenter v) * (2/(2*(v : ℝ)+1))*P| ≤
        (1/(b.prod : ℝ))*(dsBoxRemainder/(v : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        mul_comm (dsF (r-cellCenter v) * (2/(2*(v : ℝ)+1))) P, ← mul_sub, abs_mul, abs_of_nonneg hP.1]
      exact (mul_le_mul_of_nonneg_left (cell_midpoint_error h hv hr) hP.1).trans
        (mul_le_mul_of_nonneg_right hP.2 (by unfold dsBoxRemainder; positivity))
    rw [show dsIntBox dsF (v::b) s = ∫ u in a..c, J u by rfl,
      show dsF (s-centerSum (v::b)) * midWeight (v::b) =
          dsF (r-cellCenter v) * (2/(2*(v : ℝ)+1))*P by
        simp only [centerSum, midWeight, r, P]
        rw [show s-(cellCenter v+centerSum b) = s-centerSum b-cellCenter v by ring]
        ring]
    calc
      _ ≤ _ := (abs_sub_le _ (∫ u in a..c, P*F u) _).trans (add_le_add hI hQ)
      _ = _ := by
        simp only [List.length_cons, Nat.cast_succ, List.prod_cons, Nat.cast_mul]
        field_simp [hprod.ne', hv'.ne']

end

end Goldbach.DoubleSieveMeanCert
