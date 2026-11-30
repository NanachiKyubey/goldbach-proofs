import GBLinnikTransferDP
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Ring.Periodic

namespace GBLinnikTransfer
open MeasureTheory Set Finset

/-- Uniform dyadic windows, with no exclusion of binary runs. -/
def nextB (B : ℕ) (b : Bool) (j : Fin (2^B)) : Fin (2^B) :=
  ⟨next B j b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

noncomputable def binIntB {B : ℕ} (f : ℝ → ℝ) (j : Fin (2^B)) : ℝ :=
  ∫ x in (j.val:ℝ)/(2:ℝ)^B..((j.val:ℝ)+1)/(2:ℝ)^B, f x

private lemma transform_bin {B : ℕ} {f : ℝ → ℝ} (hfp : Function.Periodic f 1)
    (j : Fin (2^B)) (b : Bool) :
    (∫ x in (2*(j.val:ℝ)+(if b then 1 else 0))/(2*(2:ℝ)^B)..
      (2*(j.val:ℝ)+(if b then 1 else 0)+1)/(2*(2:ℝ)^B), f (2*x)) =
      binIntB f (nextB B b j) / 2 := by
  let bit : ℕ := if b then 1 else 0
  let m := 2 * j.val + bit
  let z := m / 2^B
  have hp : (0:ℝ) < (2:ℝ)^B := by positivity
  have hc : ((bit:ℕ):ℝ) = if b then 1 else 0 := by cases b <;> simp [bit]
  have hj : (m:ℝ) = ((nextB B b j).val : ℝ) + (2:ℝ)^B*(z:ℝ) := by
    have hm := (Nat.mod_add_div m (2^B)).symm
    exact_mod_cast hm
  have hperiod : ∀ x : ℝ, f (x + z) = f x := by
    intro x
    have h := (hfp.nat_mul z) x
    simpa using h
  rw [← hc, ← show (m:ℝ) = 2 * (j.val:ℝ)+(bit:ℝ) by simp [m]]
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0)]
  have h1 : (2:ℝ)*((m:ℝ)/(2*(2:ℝ)^B)) = ((nextB B b j).val:ℝ)/(2:ℝ)^B + z := by
    rw [hj]; field_simp
  have h2 : (2:ℝ)*(((m:ℝ)+1)/(2*(2:ℝ)^B)) = (((nextB B b j).val:ℝ)+1)/(2:ℝ)^B + z := by
    rw [hj]; field_simp; ring
  rw [h1,h2, ← intervalIntegral.integral_comp_add_right f (z:ℝ)]
  simp_rw [hperiod]
  unfold binIntB
  simp only [smul_eq_mul]
  ring

theorem binIntB_double {B : ℕ} {f : ℝ → ℝ} (hfc : Continuous f)
    (hfp : Function.Periodic f 1) (j : Fin (2^B)) :
    binIntB (fun x => f (2*x)) j =
      (binIntB f (nextB B false j) + binIntB f (nextB B true j))/2 := by
  let mid : ℝ := (2*(j.val:ℝ)+1)/(2*(2:ℝ)^B)
  have hfc' : Continuous (fun x => f (2*x)) := hfc.comp (by fun_prop)
  have h0 := transform_bin hfp j false
  have h1 := transform_bin hfp j true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
  unfold binIntB
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hfc'.intervalIntegrable (μ := volume) ((j.val:ℝ)/(2:ℝ)^B) mid)
    (hfc'.intervalIntegrable (μ := volume) mid (((j.val:ℝ)+1)/(2:ℝ)^B))]
  have hp : (0:ℝ) < (2:ℝ)^B := by positivity
  have hleft : (j.val:ℝ)/(2:ℝ)^B = 2*(j.val:ℝ)/(2*(2:ℝ)^B) := by field_simp
  have hright : ((j.val:ℝ)+1)/(2:ℝ)^B = (2*(j.val:ℝ)+1+1)/(2*(2:ℝ)^B) := by field_simp; ring
  change _ = (binIntB f (nextB B false j) + binIntB f (nextB B true j))/2
  rw [hleft,hright]
  unfold mid
  rw [h0,h1]
  ring

theorem binIntB_step {B : ℕ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hfp : Function.Periodic f 1) (hfn : ∀ x, 0 ≤ f x) (hg : Continuous g)
    (w : Fin (2^B) → ℝ) (j : Fin (2^B))
    (hgw : ∀ x ∈ Icc ((j.val:ℝ)/(2:ℝ)^B) (((j.val:ℝ)+1)/(2:ℝ)^B), g x ≤ 2*w j) :
    binIntB (fun x => g x * f (2*x)) j ≤
      step (nextB B false) (nextB B true) w (binIntB f) j := by
  have hfc : Continuous (fun x => f (2*x)) := hf.comp (by fun_prop)
  have hle : (j.val : ℝ)/(2:ℝ)^B ≤ ((j.val : ℝ)+1)/(2:ℝ)^B :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hM := intervalIntegral.integral_mono_on (μ := volume) hle
    ((hg.mul hfc).intervalIntegrable _ _)
    ((continuous_const.mul hfc).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_right (hgw x hx) (hfn (2*x)))
  refine hM.trans_eq ?_
  change (∫ x in (j.val:ℝ)/(2:ℝ)^B..((j.val:ℝ)+1)/(2:ℝ)^B, (2*w j)*f (2*x)) = _
  rw [intervalIntegral.integral_const_mul]
  change 2*w j * binIntB (fun x => f (2*x)) j = _
  rw [binIntB_double hf hfp]
  unfold step
  ring

#print axioms binIntB_double
#print axioms binIntB_step

noncomputable def orbitProduct : List (ℝ → ℝ) → ℝ → ℝ
  | [] => fun _ => 1
  | g :: gs => fun x => g x * orbitProduct gs (2*x)

theorem orbitProduct_cont {gs : List (ℝ → ℝ)} (h : gs.Forall Continuous) :
    Continuous (orbitProduct gs) := by
  induction gs with
  | nil => exact continuous_const
  | cons g gs ih =>
    rw [List.forall_cons] at h
    exact h.1.mul ((ih h.2).comp (by fun_prop))

theorem orbitProduct_period {gs : List (ℝ → ℝ)}
    (h : gs.Forall fun g => Function.Periodic g 1) :
    Function.Periodic (orbitProduct gs) 1 := by
  induction gs with
  | nil => intro x; rfl
  | cons g gs ih =>
    rw [List.forall_cons] at h
    intro x
    simp only [orbitProduct, h.1 x]
    have ht : 2*(x+1) = 2*x + (2:ℕ)*(1:ℝ) := by push_cast; ring
    rw [ht,((ih h.2).nat_mul 2) (2*x)]

theorem orbitProduct_nonneg {gs : List (ℝ → ℝ)}
    (h : gs.Forall fun g => ∀ x, 0 ≤ g x) :
    ∀ x, 0 ≤ orbitProduct gs x := by
  induction gs with
  | nil => intro x; exact zero_le_one
  | cons g gs ih =>
    rw [List.forall_cons] at h
    intro x
    exact mul_nonneg (h.1 x) (ih h.2 (2*x))

/-- Every finite schedule of nonnegative periodic weights obeys its rigorous
window-envelope transfer matrix on dyadic cells. -/
theorem binIntB_schedule {B : ℕ} {gs : List (ℝ → ℝ)}
    {ws : List (Fin (2^B) → ℝ)}
    (h : List.Forall₂ (fun g w =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x ≤ ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws) :
    ∀ j, (2:ℝ)^B * binIntB (orbitProduct gs) j ≤
        schedule (nextB B false) (nextB B true) ws (fun _ => 1) j := by
  have hproj (P : (ℝ → ℝ) → Prop) {gs ws}
      (rhs : List.Forall₂ (fun (g : ℝ → ℝ) (w : Fin (2^B) → ℝ) =>
        Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x ≤ ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws)
      (hp : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g 1 → (∀ x, 0 ≤ g x) → P g) :
      gs.Forall P := by
    induction rhs with
    | nil => simp [List.Forall]
    | cons hh _ ih =>
      rw [List.forall_cons]
      exact ⟨hp _ hh.1 hh.2.1 hh.2.2.1, ih⟩
  induction h with
  | nil =>
    intro j
    unfold orbitProduct binIntB schedule
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hn : (2:ℝ)^B ≠ 0 := by positivity
    field_simp
    ring_nf
    rfl
  | cons hg htail ih =>
    intro j
    have hc := orbitProduct_cont (hproj Continuous htail fun _ hc _ _ => hc)
    have hp := orbitProduct_period (hproj (fun f => Function.Periodic f 1) htail fun _ _ hp _ => hp)
    have hn := orbitProduct_nonneg (hproj (fun f => ∀ x, 0 ≤ f x) htail fun _ _ _ hn => hn)
    rw [orbitProduct, schedule]
    have hstep := binIntB_step hc hp hn hg.1 _ j (fun x hx => hg.2.2.2.2 j x hx.1 hx.2)
    refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_ |>.trans
      (step_mono (nextB B false) (nextB B true) _ _ _ hg.2.2.2.1 ih j)
    unfold step
    ring

theorem sum_binIntB {B : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    (∑ j : Fin (2^B), binIntB f j) = ∫ x in (0:ℝ)..1, f x := by
  unfold binIntB
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ x in (k:ℝ)/(2:ℝ)^B..((k:ℝ)+1)/(2:ℝ)^B, f x) (2^B)]
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)/(2:ℝ)^B)
    (f := f) (μ := volume) (n := 2^B) (fun k _ => hf.intervalIntegrable _ _)
  simpa using h

#print axioms binIntB_schedule
#print axioms sum_binIntB

theorem orbitIntegral_le {B : ℕ} {gs : List (ℝ → ℝ)}
    {ws : List (Fin (2^B) → ℝ)}
    (h : List.Forall₂ (fun g w =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x ≤ ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws) :
    (∫ x in (0:ℝ)..1, orbitProduct gs x) ≤
      (∑ j : Fin (2^B), schedule (nextB B false) (nextB B true) ws (fun _ => 1) j) /
        (2:ℝ)^B := by
  have hg : Continuous (orbitProduct gs) := by
    apply orbitProduct_cont
    induction h with
    | nil => simp [List.Forall]
    | cons hw _ ih => rw [List.forall_cons]; exact ⟨hw.1, ih⟩
  rw [← sum_binIntB hg]
  apply (le_div_iff₀ (show 0 < (2:ℝ)^B by positivity)).mpr
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => binIntB_schedule h j)

/-- General pure-DP certificate directly on the analytic integral, with
integer-only numeric comparisons and fixed precision. -/
theorem orbitIntegral_le_int {B : ℕ} {gs : List (ℝ → ℝ)}
    {ws : List (Fin (2^B) → ℝ)} {wI : List (Fin (2^B) → ℕ)} {d U : ℕ}
    (hd : 0 < d)
    (h : List.Forall₂ (fun g w =>
      Continuous g ∧ Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x ≤ ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws)
    (hw : List.Forall₂ (fun w u => ∀ j, 0 ≤ w j ∧ w j ≤ (u j : ℝ) / d) ws wI)
    (hU : (∑ j : Fin (2^B), scheduleNat d (nextB B false) (nextB B true) wI (fun _ => 1) j) ≤ U * 2^B) :
    (∫ x in (0:ℝ)..1, orbitProduct gs x) ≤ U := by
  apply (orbitIntegral_le h).trans
  apply (div_le_iff₀ (show 0 < (2:ℝ)^B by positivity)).mpr
  refine (Finset.sum_le_sum fun j _ => schedule_le_scheduleNat d hd _ _ (fI := fun _ => 1) hw
    (fun _ => by norm_num) j).trans ?_
  exact_mod_cast hU

#print axioms orbitIntegral_le_int
theorem binIntB_double_integrable {B : ℕ} {f : ℝ → ℝ} (hfc : ∀ a b, IntervalIntegrable (fun x => f (2*x)) volume a b)
    (hfp : Function.Periodic f 1) (j : Fin (2^B)) :
    binIntB (fun x => f (2*x)) j =
      (binIntB f (nextB B false j) + binIntB f (nextB B true j))/2 := by
  let mid : ℝ := (2*(j.val:ℝ)+1)/(2*(2:ℝ)^B)
  have h0 := transform_bin hfp j false
  have h1 := transform_bin hfp j true
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
  unfold binIntB
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hfc ((j.val:ℝ)/(2:ℝ)^B) mid)
    (hfc mid (((j.val:ℝ)+1)/(2:ℝ)^B))]
  have hp : (0:ℝ) < (2:ℝ)^B := by positivity
  have hleft : (j.val:ℝ)/(2:ℝ)^B = 2*(j.val:ℝ)/(2*(2:ℝ)^B) := by field_simp
  have hright : ((j.val:ℝ)+1)/(2:ℝ)^B = (2*(j.val:ℝ)+1+1)/(2*(2:ℝ)^B) := by field_simp; ring
  change _ = (binIntB f (nextB B false j) + binIntB f (nextB B true j))/2
  rw [hleft,hright]
  unfold mid
  rw [h0,h1]
  ring

theorem binIntB_step_integrable {B : ℕ} {f g : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable (fun x => f (2*x)) volume a b)
    (hfp : Function.Periodic f 1) (hfn : ∀ x, 0 ≤ f x)
    (hgf : ∀ a b, IntervalIntegrable (fun x => g x*f (2*x)) volume a b)
    (w : Fin (2^B) → ℝ) (j : Fin (2^B))
    (hgw : ∀ x ∈ Icc ((j.val:ℝ)/(2:ℝ)^B) (((j.val:ℝ)+1)/(2:ℝ)^B), g x ≤ 2*w j) :
    binIntB (fun x => g x * f (2*x)) j ≤
      step (nextB B false) (nextB B true) w (binIntB f) j := by
  have hle : (j.val : ℝ)/(2:ℝ)^B ≤ ((j.val : ℝ)+1)/(2:ℝ)^B :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hM := intervalIntegral.integral_mono_on (μ := volume) hle
    (hgf _ _)
    ((hf _ _).const_mul _)
    (fun x hx => mul_le_mul_of_nonneg_right (hgw x hx) (hfn (2*x)))
  refine hM.trans_eq ?_
  change (∫ x in (j.val:ℝ)/(2:ℝ)^B..((j.val:ℝ)+1)/(2:ℝ)^B, (2*w j)*f (2*x)) = _
  rw [intervalIntegral.integral_const_mul]
  change 2*w j * binIntB (fun x => f (2*x)) j = _
  rw [binIntB_double_integrable hf hfp]
  unfold step
  ring


#print axioms binIntB_step_integrable

/-- This version allows indicator weights (e.g. zeroing dyadic run cells). We
ask only for interval integrability of the finitely many products encountered. -/
theorem binIntB_schedule_integrable {B : ℕ} {gs : List (ℝ → ℝ)}
    {ws : List (Fin (2^B) → ℝ)}
    (h : List.Forall₂ (fun g w =>
      Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
      ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x < ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws)
    (hI : ∀ t, t.IsSuffix gs → ∀ a b,
      IntervalIntegrable (orbitProduct t) volume a b ∧
      IntervalIntegrable (fun x => orbitProduct t (2*x)) volume a b) :
    ∀ j, (2:ℝ)^B * binIntB (orbitProduct gs) j ≤
        schedule (nextB B false) (nextB B true) ws (fun _ => 1) j := by
  have hproj (P : (ℝ → ℝ) → Prop) {gs ws}
      (rhs : List.Forall₂ (fun (g : ℝ → ℝ) (w : Fin (2^B) → ℝ) =>
        Function.Periodic g 1 ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 ≤ w j) ∧
        ∀ j x, (j.val:ℝ)/(2:ℝ)^B ≤ x → x < ((j.val:ℝ)+1)/(2:ℝ)^B → g x ≤ 2*w j) gs ws)
      (hp : ∀ g : ℝ → ℝ, Function.Periodic g 1 → (∀ x, 0 ≤ g x) → P g) :
      gs.Forall P := by
    induction rhs with
    | nil => simp [List.Forall]
    | cons hh _ ih =>
      rw [List.forall_cons]
      exact ⟨hp _ hh.1 hh.2.1, ih⟩
  induction h with
  | nil =>
    intro j
    unfold orbitProduct binIntB schedule
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hn : (2:ℝ)^B ≠ 0 := by positivity
    field_simp
    ring_nf
    rfl
  | @cons g w gs ws hg htail ih =>
    intro j
    have hs : gs.IsSuffix (g::gs) := ⟨[g], rfl⟩
    have hfp := orbitProduct_period (hproj (fun f => Function.Periodic f 1) htail fun _ hp _ => hp)
    have hfn := orbitProduct_nonneg (hproj (fun f => ∀ x, 0 ≤ f x) htail fun _ _ hn => hn)
    have hi := ih (fun t ht a b => hI t (ht.trans hs) a b)
    rw [orbitProduct, schedule]
    have hf := fun a b => (hI gs hs a b).2
    have hgf : ∀ a b, IntervalIntegrable (fun x => g x*orbitProduct gs (2*x)) volume a b :=
      fun a b => (hI (g::gs) ⟨[], rfl⟩ a b).1
    have hle : (j.val : ℝ)/(2:ℝ)^B ≤ ((j.val : ℝ)+1)/(2:ℝ)^B :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hStep : binIntB (fun x => g x*orbitProduct gs (2*x)) j ≤
        step (nextB B false) (nextB B true) w (binIntB (orbitProduct gs)) j := by
      have hM := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hle
        (hgf _ _) ((hf _ _).const_mul (2*w j))
        (fun x hx => mul_le_mul_of_nonneg_right (hg.2.2.2 j x hx.1.le hx.2) (hfn (2*x)))
      refine hM.trans_eq ?_
      change (∫ x in (j.val:ℝ)/(2:ℝ)^B..((j.val:ℝ)+1)/(2:ℝ)^B, (2*w j)*orbitProduct gs (2*x)) = _
      rw [intervalIntegral.integral_const_mul]
      change 2*w j * binIntB (fun x => orbitProduct gs (2*x)) j = _
      rw [binIntB_double_integrable hf hfp]
      unfold step
      ring
    refine (mul_le_mul_of_nonneg_left hStep (by positivity)).trans_eq ?_ |>.trans
      (step_mono (nextB B false) (nextB B true) _ _ _ hg.2.2.1 hi j)
    unfold step
    ring

#print axioms binIntB_schedule_integrable
end GBLinnikTransfer
