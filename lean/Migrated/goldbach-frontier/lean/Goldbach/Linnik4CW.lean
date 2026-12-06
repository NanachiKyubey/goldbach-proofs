import Goldbach.Linnik4Defs
import Goldbach.Linnik4FacetData
import Goldbach.Linnik4CWCore
import Goldbach.Linnik4CWCheck01
import Goldbach.Linnik4CWCheck02
import Goldbach.Linnik4CWCheck03
import Goldbach.Linnik4CWCheck04
import Goldbach.Linnik4CWCheck05
import Goldbach.Linnik4CWCheck06
import Goldbach.Linnik4CWCheck07
import Goldbach.Linnik4CWCheck08

/-!
# Module 4C: transfer certificates

Soundness of the kernel checker `Goldbach.Linnik4.CW.checkCert` (file `Goldbach.Linnik4CWCore`):
a checked certificate gives `CWCert` of its half-space; transport to the orbit under
conjugation and swap; and `lk4_cw_of : lk4_cw facets` from the data files
`Goldbach.Linnik4CWCheck01…08`.
-/

namespace Goldbach.Linnik4.CW

open Complex Finset

noncomputable section

/-! ### Values of the integer types -/

def zR (x : Z2) : ℝ := (x.p : ℝ) - x.n

def toC (x : G4) : ℂ := ⟨(x.rp : ℝ) - x.rn, (x.ip : ℝ) - x.im⟩

@[simp] lemma toC_re (x : G4) : (toC x).re = (x.rp : ℝ) - x.rn := rfl
@[simp] lemma toC_im (x : G4) : (toC x).im = (x.ip : ℝ) - x.im := rfl

lemma toC_zero : toC G4.zero = 0 := by apply Complex.ext <;> simp [G4.zero]
lemma toC_one : toC G4.one = 1 := by apply Complex.ext <;> simp [G4.one]
lemma toC_ofNat (d : ℕ) : toC (G4.ofNat d) = (d : ℂ) := by apply Complex.ext <;> simp [G4.ofNat]

lemma toC_gadd (x y : G4) : toC (gadd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [gadd] <;> ring
lemma toC_gsub (x y : G4) : toC (gsub x y) = toC x - toC y := by
  apply Complex.ext <;> simp [gsub] <;> ring
lemma toC_gneg (x : G4) : toC (gneg x) = - toC x := by
  apply Complex.ext <;> simp [gneg]
lemma toC_gmul (x y : G4) : toC (gmul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [gmul] <;> ring
lemma toC_gnsmul (k : ℕ) (x : G4) : toC (gnsmul k x) = (k : ℂ) * toC x := by
  apply Complex.ext <;> simp [gnsmul] <;> ring
lemma toC_gconj (x : G4) : toC (gconj x) = (starRingEnd ℂ) (toC x) := by
  apply Complex.ext <;> simp [gconj]

lemma cast_tsub_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - b := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp

lemma toC_gnorm (x : G4) : toC (gnorm x) = toC x := by
  apply Complex.ext <;> simp only [gnorm, toC_re, toC_im, Nat.sub_eq, cast_tsub_sub]

lemma cast_adiff (a b : ℕ) : ((adiff a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
  unfold adiff
  rcases le_total a b with h | h
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h,
      abs_of_nonpos (by simp [h])]; simp
  · rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h,
      abs_of_nonneg (by simp [h])]; simp

lemma norm_toC_le (x : G4) : ‖toC x‖ ≤ (gabs1 x : ℝ) := by
  have := Complex.norm_le_abs_re_add_abs_im (toC x)
  simp only [gabs1, Nat.add_eq, Nat.cast_add, cast_adiff]
  simpa using this

/-! ### Polynomials -/

def ev : List G4 → ℂ → ℂ
  | [], _ => 0
  | a :: P, z => toC a + z * ev P z

@[simp] lemma ev_nil (z : ℂ) : ev [] z = 0 := rfl
@[simp] lemma ev_cons (a : G4) (P : List G4) (z : ℂ) : ev (a :: P) z = toC a + z * ev P z := rfl

lemma ev_ladd (P Q : List G4) (z : ℂ) : ev (ladd P Q) z = ev P z + ev Q z := by
  induction P generalizing Q with
  | nil => simp [ladd]
  | cons a P ih =>
    cases Q with
    | nil => simp [ladd]
    | cons b Q => simp [ladd, ih, toC_gadd]; ring

lemma ev_map_gneg (Q : List G4) (z : ℂ) : ev (Q.map gneg) z = - ev Q z := by
  induction Q with
  | nil => simp
  | cons a Q ih => simp [ih, toC_gneg]; ring

lemma ev_lsub (P Q : List G4) (z : ℂ) : ev (lsub P Q) z = ev P z - ev Q z := by
  induction P generalizing Q with
  | nil => simp [lsub, ev_map_gneg]
  | cons a P ih =>
    cases Q with
    | nil => simp [lsub]
    | cons b Q => simp [lsub, ih, toC_gsub]; ring

lemma ev_lmul (a : G4) (Q : List G4) (z : ℂ) : ev (lmul a Q) z = toC a * ev Q z := by
  induction Q with
  | nil => simp [lmul]
  | cons b Q ih => simp only [lmul, List.map_cons, ev_cons, toC_gmul] at *; rw [ih]; ring

lemma ev_lnsmul (k : ℕ) (Q : List G4) (z : ℂ) : ev (lnsmul k Q) z = (k : ℂ) * ev Q z := by
  induction Q with
  | nil => simp [lnsmul]
  | cons b Q ih => simp only [lnsmul, List.map_cons, ev_cons, toC_gnsmul] at *; rw [ih]; ring

lemma ev_conv (P Q : List G4) (z : ℂ) : ev (conv P Q) z = ev P z * ev Q z := by
  induction P with
  | nil => simp [conv]
  | cons a P ih => simp [conv, ev_ladd, ev_lmul, ih, toC_zero]; ring

lemma ev_map_gnorm (P : List G4) (z : ℂ) : ev (P.map gnorm) z = ev P z := by
  induction P with
  | nil => simp
  | cons a P ih => simp [ih, toC_gnorm]

lemma ev_nconv (P Q : List G4) (z : ℂ) : ev (nconv P Q) z = ev P z * ev Q z := by
  rw [nconv, ev_map_gnorm, ev_conv]

lemma ev_append (P Q : List G4) (z : ℂ) : ev (P ++ Q) z = ev P z + z ^ P.length * ev Q z := by
  induction P with
  | nil => simp
  | cons a P ih => simp [ih, pow_succ]; ring

lemma ev_replicate_zero (k : ℕ) (z : ℂ) : ev (List.replicate k G4.zero) z = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, toC_zero]

lemma ev_shiftR (k : ℕ) (P : List G4) (z : ℂ) : ev (shiftR k P) z = z ^ k * ev P z := by
  simp [shiftR, ev_append, ev_replicate_zero]

lemma ev_single (a : G4) (z : ℂ) : ev [a] z = toC a := by simp

lemma ev_rc_mul (P : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (rc P) z * z = z ^ P.length * (starRingEnd ℂ) (ev P z) := by
  induction P with
  | nil => simp [rc]
  | cons a P ih =>
    have e1 : rc (a :: P) = rc P ++ [gconj a] := by simp [rc]
    have hl : (rc P).length = P.length := by simp [rc]
    rw [e1, ev_append, ev_single, hl, add_mul, ih, toC_gconj]
    simp only [ev_cons, map_add, map_mul, List.length_cons, pow_succ]
    linear_combination (-(z ^ P.length * (starRingEnd ℂ) (ev P z))) * hz

lemma ev_rc (P : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (rc P) z = z ^ (P.length - 1) * (starRingEnd ℂ) (ev P z) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  cases P with
  | nil => simp [rc]
  | cons a Q =>
    have := ev_rc_mul (a :: Q) z hz
    simp only [List.length_cons, Nat.add_sub_cancel, pow_succ] at this ⊢
    exact mul_right_cancel₀ hz0 (by rw [this]; ring)

lemma ev_evens (P : List G4) (z : ℂ) : ev P z + ev P (-z) = 2 * ev (evens P) (z ^ 2) := by
  induction P using evens.induct with
  | case1 => simp [evens]
  | case2 a => simp [evens]; ring
  | case3 a b P ih => simp only [evens, ev_cons]; linear_combination z ^ 2 * ih

lemma norm_ev_le (P : List G4) (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖ev P z‖ ≤ (l1 P : ℝ) := by
  induction P with
  | nil => simp [l1]
  | cons a P ih =>
    simp only [ev_cons, l1, Nat.add_eq, Nat.cast_add]
    calc ‖toC a + z * ev P z‖ ≤ ‖toC a‖ + ‖z‖ * ‖ev P z‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (gabs1 a : ℝ) + 1 * (l1 P : ℝ) := by
          gcongr
          exact norm_toC_le a
      _ = _ := by ring

lemma continuous_ev (P : List G4) : Continuous (fun z => ev P z) := by
  induction P with
  | nil => simpa using continuous_const
  | cons a P ih => exact continuous_const.add (continuous_id.mul ih)

/-! ### The circle -/

def zc (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)

lemma norm_zc (x : ℝ) : ‖zc x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma zc_ne (x : ℝ) : zc x ≠ 0 := Complex.exp_ne_zero _
lemma zc_conj (x : ℝ) : zc x * (starRingEnd ℂ) (zc x) = 1 := by
  rw [Complex.mul_conj', norm_zc]; simp

lemma zc_add_one (x : ℝ) : zc (x + 1) = zc x := by
  unfold zc
  rw [show ((2 * Real.pi * (x + 1) : ℝ) : ℂ) * I = ((2 * Real.pi * x : ℝ) : ℂ) * I + 2 * Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma zc_half (y : ℝ) : zc (y / 2 + 1 / 2) = - zc (y / 2) := by
  unfold zc
  rw [show ((2 * Real.pi * (y / 2 + 1 / 2) : ℝ) : ℂ) * I = ((2 * Real.pi * (y / 2) : ℝ) : ℂ) * I + Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma zc_sq (y : ℝ) : zc (y / 2) ^ 2 = zc y := by
  unfold zc
  rw [sq, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma continuous_zc : Continuous zc := by
  unfold zc
  fun_prop

lemma zc_re (x : ℝ) : (zc x).re = Real.cos (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_re _
lemma zc_im (x : ℝ) : (zc x).im = Real.sin (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_im _

/-! ### Trigonometric polynomials `z ^ (-m) P z` -/

lemma ev_sqp (H : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (sqp H) z = z ^ (H.length - 1) * (Complex.normSq (ev H z) : ℂ) := by
  rw [sqp, ev_nconv, ev_rc H z hz, ← Complex.mul_conj]
  ring

lemma ev_fpoly (d : ℕ) (H : List G4) (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ev (fpoly d H) z = z ^ (H.length - 1) * ((d : ℂ) + (Complex.normSq (ev H z) : ℂ)) := by
  rw [fpoly, ev_ladd, ev_sqp H z hz, ev_shiftR, ev_single, toC_ofNat, Nat.sub_eq]
  ring

lemma ev_subOff (m : ℕ) (P : List G4) (k : ℕ) (Q : List G4) (z : ℂ) (hz : z ≠ 0) :
    ev (subOff m P k Q).2 z / z ^ (subOff m P k Q).1 = ev P z / z ^ m - ev Q z / z ^ k := by
  unfold subOff
  cases h : Nat.ble k m
  · have hkm : m ≤ k := by
      rw [← Bool.not_eq_true, Nat.ble_eq] at h; omega
    simp only [cond_false, ev_lsub, ev_shiftR, Nat.sub_eq]
    have : z ^ k = z ^ (k - m) * z ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [this]; field_simp
  · have hkm : k ≤ m := by
      rw [Nat.ble_eq] at h; exact h
    simp only [cond_true, ev_lsub, ev_shiftR, Nat.sub_eq]
    have : z ^ m = z ^ (m - k) * z ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [this]; field_simp

lemma halve_spec (m : ℕ) (P : List G4) (w : ℂ) (hw : w ≠ 0) :
    ev P w / w ^ m + ev P (-w) / (-w) ^ m = 2 * (ev (halve m P).2 (w ^ 2) / (w ^ 2) ^ (halve m P).1) := by
  unfold halve
  cases h : Nat.beq (Nat.mod m 2) 0
  · have hm : m % 2 = 1 := by
      rw [← Bool.not_eq_true, Nat.beq_eq] at h; change ¬ m % 2 = 0 at h; omega
    simp only [cond_false, Nat.add_eq]
    have hodd : Odd m := Nat.odd_iff.2 hm
    have e2 : (w ^ 2) ^ Nat.div (m + 1) 2 = w ^ (m + 1) := by
      rw [← pow_mul]; congr 1; show 2 * ((m + 1) / 2) = m + 1; omega
    have hE := ev_evens (G4.zero :: P) w
    simp only [ev_cons, toC_zero] at hE
    have h2 : 2 * ev (evens (G4.zero :: P)) (w ^ 2) = w * (ev P w - ev P (-w)) := by
      linear_combination -hE
    rw [e2, hodd.neg_pow, mul_div_assoc', h2, pow_succ]
    have hm0 : w ^ m ≠ 0 := pow_ne_zero _ hw
    field_simp
    ring
  · have hm : m % 2 = 0 := by
      rw [Nat.beq_eq] at h; exact h
    simp only [cond_true]
    have hev : Even m := Nat.even_iff.2 hm
    have e2 : (w ^ 2) ^ Nat.div m 2 = w ^ m := by
      rw [← pow_mul]; congr 1; show 2 * (m / 2) = m; omega
    have hE := ev_evens P w
    rw [e2, hev.neg_pow]
    field_simp
    linear_combination hE

/-! ### The exponential majorant -/

lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, ih, Nat.factorial_succ]

lemma ev_map_range (f : ℕ → G4) (n : ℕ) (z : ℂ) :
    ev ((List.range n).map f) z = ∑ j ∈ range n, toC (f j) * z ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, ev_append, ih, Finset.sum_range_succ]
    simp; ring

lemma toC_gpow (q : G4) (j : ℕ) : toC (gpow q j) = toC q ^ j := by
  induction j with
  | zero => simp [gpow, toC_one]
  | succ j ih => simp [gpow, toC_gnorm, toC_gmul, ih, pow_succ]

/-- `p = (t_x − i t_y) / 2¹¹`. -/
def pOf (tx ty : Z2) : ℂ := toC (qOf tx ty) / 2048

lemma wt_cast (j : ℕ) (hj : j ≤ 20) :
    (wt j : ℂ) = (2 : ℂ) ^ 220 * (Nat.factorial 20 : ℂ) / ((2048 : ℂ) ^ j * (Nat.factorial j : ℂ)) := by
  have hd : (Nat.factorial j) ∣ (Nat.factorial 20) := Nat.factorial_dvd_factorial hj
  have hf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : (2 : ℂ) ^ 220 = 2 ^ (11 * (20 - j)) * 2048 ^ j := by
    rw [show (2048 : ℂ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  simp only [wt, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, fact_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (Nat.factorial 20).div j.factorial = Nat.factorial 20 / j.factorial from rfl,
    Nat.cast_div hd hf, h2]
  field_simp

lemma CE_def : CE = Nat.mul (Nat.pow 2 401) (Nat.mul (fact 20) (fact 20)) := by unfold CE; rfl
lemma DD_def : DD = Nat.mul (Nat.pow 2 220) (fact 20) := by unfold DD; rfl

lemma DD_real : (DD : ℝ) = (2 : ℝ) ^ 220 * (fact 20 : ℝ) := by
  rw [DD_def, Nat.mul_eq, Nat.cast_mul, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]

lemma ev_spoly (tx ty : Z2) (z : ℂ) :
    ev (spoly tx ty) z = (DD : ℂ) * ∑ j ∈ range 21, (pOf tx ty * z) ^ j / (Nat.factorial j : ℂ) := by
  rw [spoly, ev_map_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 20 := by simp at hj; omega
  rw [toC_gnsmul, toC_gpow, wt_cast j hj', pOf, mul_pow, div_pow]
  have hD : (DD : ℂ) = (2 : ℂ) ^ 220 * (Nat.factorial 20 : ℂ) := by
    rw [← fact_eq]; exact_mod_cast DD_real
  rw [hD]
  have hf : (Nat.factorial j : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

lemma spoly_length (tx ty : Z2) : (spoly tx ty).length = 21 := by simp [spoly, NT]

lemma CE_eq : (CE : ℝ) = (DD : ℝ) ^ 2 / 2 ^ 39 := by
  have h : (CE : ℝ) * 2 ^ 39 = (DD : ℝ) ^ 2 := by
    rw [CE_def, DD_real, Nat.mul_eq, Nat.mul_eq, Nat.cast_mul, Nat.cast_mul, Nat.pow_eq, Nat.cast_pow,
      Nat.cast_ofNat]
    have e : (2:ℝ) ^ 401 * 2 ^ 39 = 2 ^ 220 * 2 ^ 220 := by rw [← pow_add, ← pow_add]
    linear_combination ((fact 20 : ℝ) * fact 20) * e
  rw [← h]; field_simp

lemma DD_pos : (0 : ℝ) < DD := by
  rw [DD_real, fact_eq]
  have := Nat.factorial_pos 20
  positivity

/-- the real majorant `E⁺ = |S(p z)|² + 2⁻³⁹` (unscaled). -/
def eplus (tx ty : Z2) (x : ℝ) : ℝ :=
  Complex.normSq (∑ j ∈ range 21, (pOf tx ty * zc x) ^ j / (Nat.factorial j : ℂ)) + 1 / 2 ^ 39

lemma ev_epoly (tx ty : Z2) (x : ℝ) :
    ev (epoly tx ty) (zc x) = zc x ^ 20 * (((DD : ℝ) ^ 2 * eplus tx ty x : ℝ) : ℂ) := by
  rw [epoly, ev_ladd, ev_sqp _ _ (zc_conj x), ev_shiftR, ev_single, toC_ofNat, spoly_length, ev_spoly]
  simp only [NN, eplus, Complex.normSq_mul, Complex.normSq_natCast]
  have hce : (CE : ℂ) = ((CE : ℝ) : ℂ) := by simp
  rw [hce, CE_eq]
  push_cast
  ring

lemma tauOK_norm (tx ty : Z2) (h : tauOK tx ty = true) : ‖pOf tx ty‖ ≤ 2 := by
  unfold tauOK at h
  rw [Nat.ble_eq] at h
  have h' : ((adiff tx.p tx.n : ℕ) : ℝ) * (adiff tx.p tx.n : ℕ) + (adiff ty.p ty.n : ℕ) * (adiff ty.p ty.n : ℕ)
      ≤ 16777216 := by exact_mod_cast h
  rw [cast_adiff, cast_adiff] at h'
  have hsq : ‖pOf tx ty‖ ^ 2 ≤ 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, pOf, Complex.normSq_div, Complex.normSq_apply, Complex.normSq_apply]
    simp only [toC_re, toC_im, qOf]
    have e1 : |(tx.p : ℝ) - tx.n| * |(tx.p : ℝ) - tx.n| = ((tx.p : ℝ) - tx.n) * ((tx.p : ℝ) - tx.n) :=
      abs_mul_abs_self _
    have e2 : |(ty.p : ℝ) - ty.n| * |(ty.p : ℝ) - ty.n| = ((ty.n : ℝ) - ty.p) * ((ty.n : ℝ) - ty.p) := by
      rw [abs_mul_abs_self]; ring
    norm_num
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hsq

lemma exp_two_lt : Real.exp 2 < 15 / 2 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma tilt_le_eplus (tx ty : Z2) (h : tauOK tx ty = true) (x : ℝ) :
    tilt (zR tx / 1024) (zR ty / 1024) x ≤ eplus tx ty x := by
  obtain ⟨w, hw⟩ : ∃ w, w = pOf tx ty * zc x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range 21, w ^ j / (Nat.factorial j : ℂ) := ⟨_, rfl⟩
  have hwn : ‖w‖ ≤ 2 := by rw [hw, norm_mul, norm_zc, mul_one]; exact tauOK_norm tx ty h
  have hre : 2 * w.re = zR tx / 1024 * Real.cos (2 * Real.pi * x) + zR ty / 1024 * Real.sin (2 * Real.pi * x) := by
    rw [hw, Complex.mul_re, zc_re, zc_im, pOf]
    simp [qOf, zR]
    ring
  have htilt : tilt (zR tx / 1024) (zR ty / 1024) x = ‖Complex.exp w‖ ^ 2 := by
    rw [tilt, Complex.norm_exp, sq, ← Real.exp_add, ← two_mul, hre]
  have hb := Complex.exp_bound' (x := w) (n := 21) (by
    rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
  rw [← hS] at hb
  have hT : ‖w‖ ^ 21 / (Nat.factorial 21 : ℝ) * 2 ≤ 2 ^ 21 / (Nat.factorial 21 : ℝ) * 2 := by
    gcongr
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 ^ 21 / (Nat.factorial 21 : ℝ) * 2 := ⟨_, rfl⟩
  rw [← hTdef] at hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : ‖Complex.exp w - S‖ ≤ T := hb.trans hT
  have hexp : ‖Complex.exp w‖ ≤ Real.exp 2 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm w).trans hwn)
  have hS8 : ‖S‖ ≤ 8 := by
    have := norm_sub_le_norm_sub_add_norm_sub (S) (Complex.exp w) 0
    have h2 : ‖S‖ ≤ ‖Complex.exp w‖ + T := by
      calc ‖S‖ = ‖(S - Complex.exp w) + Complex.exp w‖ := by ring_nf
        _ ≤ ‖S - Complex.exp w‖ + ‖Complex.exp w‖ := norm_add_le _ _
        _ ≤ T + ‖Complex.exp w‖ := by rw [norm_sub_rev]; gcongr
        _ = _ := by ring
    have hTs : T ≤ 1 / 10 := by rw [hTdef]; norm_num [Nat.factorial]
    have h7 := exp_two_lt
    linarith
  have h3 : ‖Complex.exp w‖ ≤ ‖S‖ + T := by
    calc ‖Complex.exp w‖ = ‖(Complex.exp w - S) + S‖ := by ring_nf
      _ ≤ ‖Complex.exp w - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ T + ‖S‖ := by gcongr
      _ = _ := by ring
  have hTT : 16 * T + T ^ 2 ≤ 1 / 2 ^ 39 := by rw [hTdef]; norm_num [Nat.factorial]
  rw [htilt, eplus, Complex.normSq_eq_norm_sq, ← hw, ← hS]
  have hS0 := norm_nonneg S
  have hE0 := norm_nonneg (Complex.exp w)
  calc ‖Complex.exp w‖ ^ 2 ≤ (‖S‖ + T) ^ 2 := by gcongr
    _ = ‖S‖ ^ 2 + 2 * T * ‖S‖ + T ^ 2 := by ring
    _ ≤ ‖S‖ ^ 2 + 2 * T * 8 + T ^ 2 := by gcongr
    _ ≤ ‖S‖ ^ 2 + 1 / 2 ^ 39 := by linarith

/-! ### Sum-of-squares positivity -/

lemma sosOK_sound (G : ℕ × List G4) (s : Sos) (h : sosOK G s = true) (x : ℝ) :
    0 < (ev G.2 (zc x) / zc x ^ G.1).re := by
  unfold sosOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hd, hR⟩ := h
  have hz0 : zc x ≠ 0 := zc_ne x
  have hsub := ev_subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H)) (zc x) hz0
  set R := subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H))
  have hQ : ev (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H)) (zc x) / zc x ^ (Nat.sub s.H.length 1) =
      (((2 : ℝ) ^ s.e * (s.d + Complex.normSq (ev s.H (zc x))) : ℝ) : ℂ) := by
    rw [ev_lnsmul, ev_fpoly _ _ _ (zc_conj x), Nat.sub_eq]
    have : zc x ^ (s.H.length - 1) ≠ 0 := pow_ne_zero _ hz0
    field_simp
    simp only [Nat.pow_eq]; push_cast; ring
  have hG : ev G.2 (zc x) / zc x ^ G.1 = (((2 : ℝ) ^ s.e * (s.d + Complex.normSq (ev s.H (zc x))) : ℝ) : ℂ) +
      ev R.2 (zc x) / zc x ^ R.1 := by rw [hsub, hQ]; ring
  have hRn : ‖ev R.2 (zc x) / zc x ^ R.1‖ ≤ (l1 R.2 : ℝ) := by
    rw [norm_div, norm_pow, norm_zc, one_pow, div_one]
    exact norm_ev_le _ _ (by rw [norm_zc])
  have hR' : (2 : ℝ) * (l1 R.2 : ℝ) ≤ (2 : ℝ) ^ s.e * s.d := by
    have : 2 * l1 R.2 ≤ 2 ^ s.e * s.d := by simpa [Nat.mul_eq, Nat.pow_eq] using hR
    exact_mod_cast this
  have hd' : (1 : ℝ) ≤ s.d := by exact_mod_cast hd
  have hre : -(l1 R.2 : ℝ) ≤ (ev R.2 (zc x) / zc x ^ R.1).re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hRn)
  rw [hG, Complex.add_re, Complex.ofReal_re]
  have hn := Complex.normSq_nonneg (ev s.H (zc x))
  have h2e : (0 : ℝ) < 2 ^ s.e := by positivity
  nlinarith

/-! ### One transfer inequality -/

/-- `f = d + |H(z)|²`. -/
def fval (f : FS) (x : ℝ) : ℝ := (f.d : ℝ) + Complex.normSq (ev f.H (zc x))

lemma ev_fpoly_zc (f : FS) (x : ℝ) :
    ev (fpoly f.d f.H) (zc x) / zc x ^ (Nat.sub f.H.length 1) = ((fval f x : ℝ) : ℂ) := by
  rw [ev_fpoly _ _ _ (zc_conj x), Nat.sub_eq, fval]
  have : zc x ^ (f.H.length - 1) ≠ 0 := pow_ne_zero _ (zc_ne x)
  field_simp
  push_cast; ring

lemma fval_pos (f : FS) (h : 1 ≤ f.d) (x : ℝ) : 0 < fval f x := by
  have : (1 : ℝ) ≤ f.d := by exact_mod_cast h
  have := Complex.normSq_nonneg (ev f.H (zc x))
  unfold fval; linarith

lemma fval_periodic (f : FS) : Function.Periodic (fval f) 1 := by
  intro x; simp [fval, zc_add_one]

lemma fval_continuous (f : FS) : Continuous (fval f) := by
  unfold fval
  exact continuous_const.add (Complex.continuous_normSq.comp ((continuous_ev f.H).comp continuous_zc))

lemma prod_value (tx ty : Z2) (fb : FS) (u : ℝ) :
    ev (nconv (epoly tx ty) (fpoly fb.d fb.H)) (zc u) / zc u ^ (Nat.add NN (Nat.sub fb.H.length 1)) =
      ((((DD : ℝ) ^ 2 * eplus tx ty u) * fval fb u : ℝ) : ℂ) := by
  have h2 : zc u ^ (Nat.sub fb.H.length 1) ≠ 0 := pow_ne_zero _ (zc_ne u)
  have hF : ev (fpoly fb.d fb.H) (zc u) = ((fval fb u : ℝ) : ℂ) * zc u ^ (Nat.sub fb.H.length 1) := by
    rw [← ev_fpoly_zc fb u]; field_simp
  rw [ev_nconv, Nat.add_eq, pow_add, hF, ev_epoly]
  have h1 : zc u ^ 20 ≠ 0 := pow_ne_zero _ (zc_ne u)
  have h0 := zc_ne u
  simp only [NN]
  field_simp
  push_cast; ring

lemma transfer_bound (mn : ℕ) (fa fb : FS) (tx ty : Z2) (s : Sos) (ht : tauOK tx ty = true)
    (hb : 1 ≤ fb.d) (hG : sosOK (gpolyOf mn fa tx ty fb) s = true) (y : ℝ) :
    transfer (zR tx / 1024) (zR ty / 1024) (fval fb) y ≤ ((mn : ℝ) / 2 ^ 40) * fval fa y := by
  have hpos := sosOK_sound _ _ hG y
  set M := Nat.add NN (Nat.sub fb.H.length 1)
  set P := nconv (epoly tx ty) (fpoly fb.d fb.H)
  have hL : lprod tx ty fb = halve M P := rfl
  -- the doubling step
  have hhalf := halve_spec M P (zc (y / 2)) (zc_ne _)
  rw [← zc_half, zc_sq, prod_value, prod_value] at hhalf
  -- the value of G
  have hGv : ev (gpolyOf mn fa tx ty fb).2 (zc y) / zc y ^ (gpolyOf mn fa tx ty fb).1 =
      ((mn : ℂ) * ((DD : ℂ) * DD)) * ((fval fa y : ℝ) : ℂ) -
        (TWO40 : ℂ) * (ev (halve M P).2 (zc y) / zc y ^ (halve M P).1) := by
    unfold gpolyOf
    rw [ev_subOff _ _ _ _ _ (zc_ne y), ev_lnsmul, ev_lnsmul, ← hL, mul_div_assoc, mul_div_assoc,
      ev_fpoly_zc]
    simp only [Nat.mul_eq]; push_cast; ring
  rw [hGv] at hpos
  have hre : (ev (halve M P).2 (zc y) / zc y ^ (halve M P).1).re =
      ((DD : ℝ) ^ 2 * eplus tx ty (y / 2) * fval fb (y / 2) +
        (DD : ℝ) ^ 2 * eplus tx ty (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2)) / 2 := by
    have := congrArg Complex.re hhalf
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re] at this
    norm_num at this
    linarith
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero, zero_mul] at hpos
  rw [hre] at hpos
  have hD := DD_pos
  have hT : (TWO40 : ℝ) = 2 ^ 40 := by simp [TWO40]; norm_num
  rw [hT] at hpos
  have e1 := tilt_le_eplus tx ty ht (y / 2)
  have e2 := tilt_le_eplus tx ty ht (y / 2 + 1 / 2)
  have p1 := fval_pos fb hb (y / 2)
  have p2 := fval_pos fb hb (y / 2 + 1 / 2)
  unfold transfer
  have k1 : tilt (zR tx / 1024) (zR ty / 1024) (y / 2) * fval fb (y / 2) ≤
      eplus tx ty (y / 2) * fval fb (y / 2) := mul_le_mul_of_nonneg_right e1 p1.le
  have k2 : tilt (zR tx / 1024) (zR ty / 1024) (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2) ≤
      eplus tx ty (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2) := mul_le_mul_of_nonneg_right e2 p2.le
  have hD2 : (0 : ℝ) < (DD : ℝ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 40)]
  have key : (2 : ℝ) ^ 40 * ((eplus tx ty (y / 2) * fval fb (y / 2) +
      eplus tx ty (y / 2 + 1 / 2) * fval fb (y / 2 + 1 / 2)) / 2) * (DD : ℝ) ^ 2 <
      (mn : ℝ) * fval fa y * (DD : ℝ) ^ 2 := by nlinarith
  have := lt_of_mul_lt_mul_right key hD2.le
  nlinarith

/-! ### The logarithmic condition -/

lemma nsum_append (a b : List ℕ) : nsum (a ++ b) = nsum a + nsum b := by
  induction a with
  | nil => simp [nsum]
  | cons x a ih => simp [nsum, ih, Nat.add_assoc]

lemma nsum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((nsum ((List.range n).map f) : ℕ) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    rw [List.range_succ, List.map_append, nsum_append, Nat.cast_add, ih, Finset.sum_range_succ]
    simp [nsum]

lemma lterm_div (bn bd i : ℕ) (hbd : 1 ≤ bd) (hi : i ≤ 31) :
    (lterm bn bd i : ℝ) / (lden bd : ℝ) = (2 * (bn : ℝ) / bd) ^ i / (Nat.factorial i : ℝ) := by
  have hd : (Nat.factorial i) ∣ (Nat.factorial 31) := Nat.factorial_dvd_factorial hi
  have hf : (Nat.factorial i : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hf31 : (Nat.factorial 31 : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 31
  have hb : (bd : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ bd := by exact_mod_cast hbd
                               positivity
  have hp : (bd : ℝ) ^ 31 = (bd : ℝ) ^ (31 - i) * (bd : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  simp only [lterm, lden, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, fact_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (Nat.factorial 31).div (Nat.factorial i) = Nat.factorial 31 / Nat.factorial i from rfl,
    Nat.cast_div hd hf, hp, div_pow]
  field_simp

lemma lnum_le (bn bd : ℕ) (hbd : 1 ≤ bd) :
    (lnum bn bd : ℝ) / (lden bd : ℝ) ≤ Real.exp (2 * (bn : ℝ) / bd) := by
  have hb : (0 : ℝ) ≤ 2 * (bn : ℝ) / bd := by positivity
  rw [lnum, nsum_map_range, Finset.sum_div]
  calc ∑ i ∈ range KX, (lterm bn bd i : ℝ) / (lden bd : ℝ)
      = ∑ i ∈ range 32, (2 * (bn : ℝ) / bd) ^ i / (Nat.factorial i : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i ≤ 31 := by simp at hi; omega
        exact lterm_div bn bd i hbd this
    _ ≤ _ := Real.sum_le_exp_of_nonneg hb 32

lemma lden_pos (bd : ℕ) (hbd : 1 ≤ bd) : (0 : ℝ) < (lden bd : ℝ) := by
  simp only [lden, Nat.mul_eq, Nat.pow_eq, fact_eq, Nat.cast_mul, Nat.cast_pow]
  have : (1 : ℝ) ≤ bd := by exact_mod_cast hbd
  have := Nat.factorial_pos 31
  positivity

lemma log_bound (m1 m2 bn bd : ℕ) (h1 : 1 ≤ m1) (h2 : 1 ≤ m2) (hbd : 1 ≤ bd)
    (h : logOK m1 m2 bn bd = true) :
    Real.log ((m1 : ℝ) / 2 ^ 40 * ((m2 : ℝ) / 2 ^ 40)) / 2 + Linnik.rate * Real.log 2 ≤ (bn : ℝ) / bd := by
  unfold logOK at h
  rw [Nat.ble_eq] at h
  simp only [Nat.mul_eq, Nat.pow_eq] at h
  have hR := (Nat.cast_le (α := ℝ)).2 h
  push_cast at hR
  have hc : (2 : ℝ) ^ 8000 = ((2 : ℝ) ^ 40) ^ 200 := pow_mul (2 : ℝ) 40 200
  rw [hc] at hR
  have hl := lden_pos bd hbd
  have hm1 : (1 : ℝ) ≤ m1 := by exact_mod_cast h1
  have hm2 : (1 : ℝ) ≤ m2 := by exact_mod_cast h2
  have hLe := lnum_le bn bd hbd
  have hL0 : 0 ≤ (lnum bn bd : ℝ) / (lden bd : ℝ) := div_nonneg (Nat.cast_nonneg _) hl.le
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ 40 := by positivity
  generalize (2 : ℝ) ^ 40 = c at hR hc0 ⊢
  have hX0 : 0 < (m1 : ℝ) / c * ((m2 : ℝ) / c) := by positivity
  have hXp : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * 2 ^ 67 ≤ ((lnum bn bd : ℝ) / (lden bd : ℝ)) ^ 100 := by
    rw [div_pow, le_div_iff₀ (pow_pos hl 100)]
    have e : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * c ^ 200 = ((m1 : ℝ) * m2) ^ 100 := by
      field_simp
    have h8 : (0 : ℝ) < c ^ 200 := by positivity
    rw [← e] at hR
    have : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * 2 ^ 67 * (lden bd : ℝ) ^ 100 * c ^ 200
        ≤ (lnum bn bd : ℝ) ^ 100 * c ^ 200 := by linarith
    exact le_of_mul_le_mul_right this h8
  have hfin : ((m1 : ℝ) / c * ((m2 : ℝ) / c)) ^ 100 * 2 ^ 67 ≤ Real.exp (2 * (bn : ℝ) / bd) ^ 100 :=
    hXp.trans (pow_le_pow_left₀ hL0 hLe 100)
  have hlog := Real.log_le_log (by positivity) hfin
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← Real.exp_nat_mul,
    Real.log_exp] at hlog
  unfold Linnik.rate
  push_cast at hlog
  have e2 : 2 * (bn : ℝ) / bd = 2 * ((bn : ℝ) / bd) := by ring
  rw [e2] at hlog
  linarith

/-! ### Soundness of a checked certificate -/

theorem cwcert_of_check (c : Cert) (hc : checkCert c = true) (h : HalfSpace)
    (h1 : h.a1 = zR c.t0 / 1024) (h2 : h.a2 = zR c.t1 / 1024) (h3 : h.a3 = zR c.t2 / 1024)
    (h4 : h.a4 = zR c.t3 / 1024) (hb : (c.bn : ℝ) / c.bd ≤ h.b) : CWCert h := by
  unfold checkCert at hc
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht1, ht2⟩, hf1⟩, hf2⟩, hm1⟩, hm2⟩, hbd⟩, hg1⟩, hg2⟩, hlog⟩ := hc
  have hm1' : (1 : ℝ) ≤ c.m1 := by exact_mod_cast hm1
  have hm2' : (1 : ℝ) ≤ c.m2 := by exact_mod_cast hm2
  refine ⟨fval c.f1, fval c.f2, (c.m1 : ℝ) / 2 ^ 40, (c.m2 : ℝ) / 2 ^ 40, fval_continuous _,
    fval_continuous _, fval_periodic _, fval_periodic _, fval_pos _ hf1, fval_pos _ hf2,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · intro y
    rw [h1, h2]
    exact transfer_bound c.m1 c.f1 c.f2 c.t0 c.t1 c.g1 ht1 hf2 hg1 y
  · intro y
    rw [h3, h4]
    exact transfer_bound c.m2 c.f2 c.f1 c.t2 c.t3 c.g2 ht2 hf1 hg2 y
  · exact (log_bound c.m1 c.m2 c.bn c.bd hm1 hm2 hbd hlog).trans hb

/-! ### Transport to the orbit: conjugation and swap -/

/-- conjugation `(τ_x, τ_y) ↦ (τ_x, −τ_y)` in both components. -/
def conjH (h : HalfSpace) : HalfSpace := ⟨h.a1, -h.a2, h.a3, -h.a4, h.b⟩

lemma tilt_neg (a b x : ℝ) : tilt a (-b) x = tilt a b (-x) := by
  unfold tilt
  rw [mul_neg, Real.cos_neg, Real.sin_neg]
  ring_nf

lemma tilt_add_one (a b x : ℝ) : tilt a b (x + 1) = tilt a b x := by
  unfold tilt
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

lemma transfer_conj (a b : ℝ) (f : ℝ → ℝ) (hf : Function.Periodic f 1) (y : ℝ) :
    transfer a (-b) (fun x => f (-x)) y = transfer a b f (-y) := by
  unfold transfer
  have e : -y / 2 + 1 / 2 = -(y / 2 + 1 / 2) + 1 := by ring
  rw [tilt_neg, tilt_neg, e, tilt_add_one, hf, neg_div]

theorem cwcert_conj (h : HalfSpace) (hh : CWCert h) : CWCert (conjH h) := by
  obtain ⟨f₁, f₂, μ₁, μ₂, c1, c2, p1, p2, q1, q2, m1, m2, i1, i2, hl⟩ := hh
  refine ⟨fun x => f₁ (-x), fun x => f₂ (-x), μ₁, μ₂, c1.comp continuous_neg, c2.comp continuous_neg,
    ?_, ?_, fun x => q1 _, fun x => q2 _, m1, m2, ?_, ?_, hl⟩
  · intro x; simp only; rw [neg_add, ← sub_eq_add_neg, p1.sub_eq]
  · intro x; simp only; rw [neg_add, ← sub_eq_add_neg, p2.sub_eq]
  · intro y; simp only [conjH]; rw [transfer_conj _ _ _ p2]; exact i1 _
  · intro y; simp only [conjH]; rw [transfer_conj _ _ _ p1]; exact i2 _

theorem cwcert_swap (h : HalfSpace) (hh : CWCert h) : CWCert h.swap := by
  obtain ⟨f₁, f₂, μ₁, μ₂, c1, c2, p1, p2, q1, q2, m1, m2, i1, i2, hl⟩ := hh
  refine ⟨f₂, f₁, μ₂, μ₁, c2, c1, p2, p1, q2, q1, m2, m1, i2, i1, ?_⟩
  simpa [HalfSpace.swap, mul_comm] using hl

/-! ### All base certificates -/

/-- the half-space of a certificate. -/
def certHS (c : Cert) : HalfSpace :=
  ⟨zR c.t0 / 1024, zR c.t1 / 1024, zR c.t2 / 1024, zR c.t3 / 1024, (c.bn : ℝ) / c.bd⟩

def allCerts : List Cert :=
  Check01.certs ++ Check02.certs ++ Check03.certs ++ Check04.certs ++ Check05.certs ++
    Check06.certs ++ Check07.certs ++ Check08.certs

theorem allCerts_ok : allOK allCerts = true :=
  allOK_append (allOK_append (allOK_append (allOK_append (allOK_append (allOK_append
    (allOK_append Check01.ok Check02.ok) Check03.ok) Check04.ok) Check05.ok) Check06.ok) Check07.ok)
    Check08.ok

theorem cwcert_certHS (c : Cert) (hc : c ∈ allCerts) : CWCert (certHS c) := by
  have h := allCerts_ok
  simp only [allOK, List.all_eq_true] at h
  exact cwcert_of_check c (h c hc) (certHS c) rfl rfl rfl rfl le_rfl

/-- the orbit of a half-space under conjugation and swap. -/
def orbitHS (h : HalfSpace) : List HalfSpace := [h, conjH h, h.swap, (conjH h).swap]

theorem cwcert_orbit (h : HalfSpace) (hh : CWCert h) : ∀ g ∈ orbitHS h, CWCert g := by
  intro g hg
  simp only [orbitHS, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact hh
  · exact cwcert_conj _ hh
  · exact cwcert_swap _ hh
  · exact cwcert_swap _ (cwcert_conj _ hh)

/-- `lk4_cw` for every list of half-spaces drawn from the orbits of the certified base facets. -/
theorem lk4_cw_of_orbits (F : List HalfSpace)
    (hF : ∀ g ∈ F, ∃ c ∈ allCerts, g ∈ orbitHS (certHS c)) : lk4_cw F := by
  intro g hg
  obtain ⟨c, hc, hgc⟩ := hF g hg
  exact cwcert_orbit _ (cwcert_certHS c hc) g hgc

/-! ### The facet table of module 4M -/

/-- certificate `c` carries the integers of base facet `f`. -/
def matchB (c : Cert) (f : BaseFacet) : Bool :=
  Nat.beq c.t0.p f.a1.p && Nat.beq c.t0.n f.a1.n && Nat.beq c.t1.p f.a2.p && Nat.beq c.t1.n f.a2.n &&
  Nat.beq c.t2.p f.a3.p && Nat.beq c.t2.n f.a3.n && Nat.beq c.t3.p f.a4.p && Nat.beq c.t3.n f.a4.n &&
  Nat.beq c.bn f.bn && Nat.beq c.bd 1000000000000000

def matchAll : List Cert → List BaseFacet → Bool
  | [], [] => true
  | c :: l, f :: m => matchB c f && matchAll l m
  | _, _ => false

theorem matchAll_mem : ∀ (l : List Cert) (m : List BaseFacet), matchAll l m = true →
    ∀ f ∈ m, ∃ c ∈ l, matchB c f = true
  | [], [], _, f, hf => by simp at hf
  | c :: l, f' :: m, h, f, hf => by
    simp only [matchAll, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨c, List.mem_cons_self .., h.1⟩
    · obtain ⟨c', hc', h'⟩ := matchAll_mem l m h.2 f hf
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
  | [], _ :: _, h, _, _ => by simp [matchAll] at h
  | _ :: _, [], h, _, _ => by simp [matchAll] at h

theorem certHS_of_match (c : Cert) (f : BaseFacet) (h : matchB c f = true) : certHS c = f.toHS := by
  simp only [matchB, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp only [certHS, BaseFacet.toHS, zR, MCore.Z2.val, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  norm_num

set_option maxRecDepth 100000 in
theorem matchAll_ok : matchAll allCerts baseFacets = true := by decide +kernel

lemma orbit_toHS (f : BaseFacet) : ∀ g ∈ f.orbit, g.toHS ∈ orbitHS f.toHS := by
  intro g hg
  simp only [BaseFacet.orbit, List.mem_cons, List.not_mem_nil, or_false] at hg
  simp only [orbitHS, List.mem_cons, List.not_mem_nil, or_false]
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (toHS_conj f))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ?_))
    show f.conj.toHS.swap = (conjH f.toHS).swap
    rw [toHS_conj]; rfl

/-- **Module 4C.** Every facet of the certified region has a Collatz–Wielandt certificate. -/
theorem lk4_cw_of : lk4_cw facets := by
  apply lk4_cw_of_orbits
  intro h hh
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
  obtain ⟨f, hf, hgf⟩ := mem_facetsB.1 hg
  obtain ⟨c, hc, hm⟩ := matchAll_mem _ _ matchAll_ok f hf
  exact ⟨c, hc, by rw [certHS_of_match c f hm]; exact orbit_toHS f g hgf⟩

end

end Goldbach.Linnik4.CW
