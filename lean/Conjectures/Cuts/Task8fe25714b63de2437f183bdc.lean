import Conjectures.Cuts.Task064f81fcd8f1bd99501d8fe7

/- At a fixed horizontal line, apply the cumulative zero moment to decreasing
   height weights. This retains cancellation across the 13 upper bounds.
   The finite rational certificate bounds the pointwise kernel on 137 cells.
   Finally, L exp(-L (1-β)) decreases with L throughout the relevant strip. -/
namespace GoldbachPsi1500

section
open Finset
namespace PsiFinishTools

theorem scale_exp {L u : ℝ} (hL : 1500 ≤ L) (hu : (1:ℝ)/600 ≤ u) :
    L * Real.exp (-L*u) ≤ 1500 * Real.exp (-1500*u) := by
  have h : L/1500 ≤ 1+(L-1500)*u := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL)
      (sub_nonneg.mpr (show 1 / (1500:ℝ) ≤ u by linarith only [hu]))]
  have he : L/1500 ≤ Real.exp ((L-1500)*u) := h.trans (by linarith only [Real.add_one_le_exp ((L-1500)*u)])
  have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<1500)).mp he)
    (Real.exp_nonneg (-L*u))
  calc
    _ ≤ (Real.exp ((L-1500)*u)*1500)*Real.exp (-L*u) := hv
    _ = 1500*(Real.exp ((L-1500)*u)*Real.exp (-L*u)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private theorem in_dyadic {x : ℝ} {a b : ℕ}
    (hx : (2:ℝ)^a < x) (hu : x ≤ (2:ℝ)^(a+b)) :
    ∃ j < b, (2:ℝ)^(a+j) < x ∧ x ≤ (2:ℝ)^(a+j+1) := by
  induction b with
  | zero => simp at hu; linarith
  | succ b ih =>
    by_cases h : x ≤ (2:ℝ)^(a+b)
    · obtain ⟨j,hj,hx',hu'⟩ := ih h
      exact ⟨j,by omega,hx',hu'⟩
    · exact ⟨b,by omega,lt_of_not_ge h,by simpa only [Nat.add_succ] using hu⟩

theorem middle_kernel_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ 10^20 ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * Band2500.kernel z.im) ≤ 5000 := by
  classical
  let bucket (j : ℕ) (z : ℂ) := (2:ℝ)^(9+j) < z.im ∧ z.im ≤ (2:ℝ)^(9+j+1)
  let f (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℝ) * Band2500.kernel z.im
  have hn (z : ℂ) (hz : z ∈ S) : 0 ≤ f z := by
    have him : 0 < z.im := by linarith only [(hs z hz).2.2.1]
    dsimp [f,Band2500.kernel]; exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
  have hrow (j : ℕ) (hj : j < 58) : (∑ z ∈ S.filter (bucket j), f z) ≤ 50 := by
    let T := (2:ℝ)^(9+j)
    have hT : 0 < T := by dsimp [T]; positivity
    have h2 : (2:ℝ)^(9+j+1) = 2*T := by dsimp [T]; rw [pow_succ]; ring
    have hge : 1000 ≤ 2*T := by
      have hq := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 9 ≤ 9+j)
      dsimp [T]; norm_num at hq; linarith only [hq]
    have hl : Real.log (2*T) ≤ 47 := by
      rw [← h2,Real.log_pow]
      have hp : ((9+j+1 : ℕ):ℝ) ≤ 67 := by exact_mod_cast (show 9+j+1 ≤ 67 by omega)
      have h67 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ Real.log 2)
      linarith only [h67,Real.log_two_lt_d9]
    let W := S.filter (bucket j)
    have hcnt := Band2500.positive_count hge W (fun z hz => by
      obtain ⟨hS,hB⟩ := mem_filter.mp hz
      obtain ⟨h0,h1,hlo,_,hzeta⟩ := hs z hS
      exact ⟨h0,h1,by linarith,h2 ▸ hB.2,hzeta⟩)
    have lim : (2+2e-13:ℝ) / T ≥ 0 := by positivity
    calc
      _ ≤ ∑ z ∈ W, (analyticOrderNatAt riemannZeta z : ℝ) * ((2+2e-13)/T) := by
        apply sum_le_sum; intro z hz
        obtain ⟨_,hb⟩ := mem_filter.mp hz
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hker : Band2500.kernel z.im ≤ (2+2e-13)/z.im := by
          unfold Band2500.kernel
          exact (min_le_left _ _).trans_eq (by norm_num)
        exact hker.trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2+2e-13) hT hb.1.le)
      _ = (∑ z ∈ W, (analyticOrderNatAt riemannZeta z : ℝ)) * ((2+2e-13)/T) := (sum_mul ..).symm
      _ ≤ (0.22*(2*T)*47)*((2+2e-13)/T) :=
        mul_le_mul_of_nonneg_right (hcnt.trans (mul_le_mul_of_nonneg_left hl (by positivity))) lim
      _ ≤ 50 := by field_simp; linarith only [hT]
  calc
    _ ≤ ∑ z ∈ S, ∑ j ∈ range 58, if bucket j z then f z else 0 := by
      apply sum_le_sum
      intro z hz
      have vz := hs z hz
      obtain ⟨j,hj,hjL,hjU⟩ := in_dyadic (a:=9) (b:=58)
        ((by norm_num : (2:ℝ)^9 ≤ 1000).trans_lt vz.2.2.1)
        (vz.2.2.2.1.trans (by norm_num))
      have hb : bucket j z := ⟨hjL,hjU⟩
      calc
        _ = (if bucket j z then f z else 0) := by rw [if_pos hb]
        _ ≤ _ := single_le_sum (f:= fun j => if bucket j z then f z else 0)
          (fun _ _ => by split_ifs <;> first | exact hn z hz | exact le_rfl) (mem_range.mpr hj)
    _ = ∑ j ∈ range 58, ∑ z ∈ S.filter (bucket j), f z := by rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ _j ∈ range 58, (50:ℝ) := sum_le_sum (fun j hj => hrow j (mem_range.mp hj))
    _ ≤ _ := by norm_num

theorem weighted_prefix_bound {ι : Type*} [DecidableEq ι] (S : Finset ℂ) (I : Finset ι)
    (mass floorTerm residual : ℂ → ℝ) (a : ℝ) (w cap : ι → ℝ) (P : ι → ℂ → Prop)
    [∀ i, DecidablePred (P i)] (ha : 0 ≤ a) (hw : ∀ i ∈ I, 0 ≤ w i)
    (pt : ∀ z ∈ S, mass z ≤ a * floorTerm z + residual z * ∑ i ∈ I, if P i z then w i else 0)
    {B : ℝ} (floorBound : ∑ z ∈ S, floorTerm z ≤ B)
    (prefixBound : ∀ i ∈ I, ∑ z ∈ S.filter (P i), residual z ≤ cap i) :
    ∑ z ∈ S, mass z ≤ a * B + ∑ i ∈ I, w i * cap i := by
  calc
    _ ≤ ∑ z ∈ S, (a*floorTerm z + residual z * ∑ i ∈ I, if P i z then w i else 0) := sum_le_sum pt
    _ = a*(∑ z ∈ S, floorTerm z) + ∑ i ∈ I, w i * (∑ z ∈ S.filter (P i), residual z) := by
      rw [sum_add_distrib, ← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases h : P i z <;> simp [h,mul_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left floorBound ha)
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (prefixBound i hi) (hw i hi))

end PsiFinishTools
end

section
namespace Psi1500Cert

open Real Complex Finset Band2500 Band2500.Cert

def T (i : Fin 13) : ℝ := (Band2500.heightAt (i.val+1) : ℝ)

def jq : Fin 13 → ℚ := ![200,245,285,315,350,380,420,490,530,610,750,1010,3000]

def dq : Fin 13 → ℚ := fun i =>
  ![0,0,200,1300,2500,1900,1450,1000,830,335,152,30,3] i / 1e16

def J (i : Fin 13) : ℝ := jq i
def d (i : Fin 13) : ℝ := dq i

private theorem lift_q {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h

theorem d_nonneg (i : Fin 13) : 0 ≤ d i := by
  change (0:ℝ) ≤ (dq i:ℝ)
  exact_mod_cast (show 0 ≤ dq i by fin_cases i <;> decide +kernel)

theorem budget : (∑ i : Fin 13, d i * J i) ≤ 4.45e-10 := by
  have h := lift_q (show (∑ i : Fin 13, dq i * jq i) ≤ 4.45e-10 by decide +kernel)
  push_cast at h
  exact h

theorem t_cast (i : Fin 13) : ((schedule i).t:ℝ) = T i := by
  fin_cases i <;> rfl

def mix (r : Row) : ℚ := (r.b/2+0.022)/((1+r.b)/2)
def interp (r : Row) : ℚ := mix r*r.a+(1-mix r)*r.c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_ok (i : Fin 13) :
    interp (schedule i) < radix ∧
    (1.651*expHi (interp (schedule i))+8*(schedule i).l+60)/6.28 ≤ jq i := by
  fin_cases i <;> decide +kernel

theorem moment_row (i : Fin 13) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ T i ∧ riemannZeta z = 0) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z:ℝ) * max (z.re-0.978) 0) ≤ J i := by
  let r := schedule i
  obtain ⟨geo,edge,_⟩ := schedule_valid i
  have original : r.Geometry := geo
  obtain ⟨hTX,hfloor,hlog,hsize,hl,_⟩ := Row.geometry_bounds geo
  obtain ⟨ht,_,_,hb,hb',_,_,_,_,_,_,_,_,_,_⟩ := geo
  have htpos : (0:ℝ) < r.t := by exact_mod_cast (show 0 < r.t by dsimp [r]; omega)
  have bp : (0:ℝ) < r.b := by exact_mod_cast hb
  have hx1 : 1 ≤ (r.x:ℝ) := by exact_mod_cast (show 1 ≤ r.x by dsimp [r]; omega)
  have lp : (0:ℝ) < leftBound r.t r.x := by
    have logx := Real.log_nonneg hx1
    unfold leftBound
    positivity
  have rp : (0:ℝ) < rightBound r.t r.x r.b := by
    have h : 0 ≤ longBound r.t r.x (r.t/100) r.b := sq_nonneg _
    have htr : 0 < (r.t:ℝ) := htpos
    have gx : (0:ℝ) < StageTwoBand.Row28.H r.x - StageTwoBand.Row28.H r.t := by
      obtain ⟨_,_,_,_,_,hg⟩ := Row.geometry_bounds original
      have h3 : (3:ℚ) ≤ r.g := original.2.2.2.2.2.2.2.2.1
      have hh := lift_q h3
      push_cast at hh
      linarith
    unfold rightBound
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) h) (by positivity)
  have line : (mix r:ℝ) = ((r.b:ℝ)/2+0.022)/((1+(r.b:ℝ))/2) := by
    unfold mix
    push_cast
    ring
  have hθ : 0 ≤ (mix r:ℝ) ∧ (mix r:ℝ) ≤ 1 := by
    rw [line]
    constructor
    · positivity
    · apply (div_le_one (by linarith)).mpr
      linarith
  have logL := (Real.log_le_iff_le_exp lp).mpr (Row.left_bound original edge)
  have logR := (Real.log_le_iff_le_exp rp).mpr (Row.right_bound original edge)
  have cap : energyCap r.t r.x 0.978 r.b ≤ 1.651*(expHi (interp r):ℝ) := by
    have eq : (1+(r.b:ℝ)/2-0.978)/(1+(r.b:ℝ)/2-1/2) = (mix r:ℝ) := by rw [line]; ring
    dsimp only [energyCap]
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (le_expHi _ (rows_ok i).1)
    apply Real.exp_le_exp.mpr
    unfold interp
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left logL hθ.1)
      (mul_le_mul_of_nonneg_left logR (sub_nonneg.mpr hθ.2))
  have h := littlewood_moment ht hTX hfloor hlog hsize
    (m := (0.978:ℝ)) (by norm_num) bp (by exact_mod_cast hb') S
    (fun z hz => ⟨(hs z hz).2.1,by linarith [(hs z hz).2.2.1],
      by rw [t_cast]; exact (hs z hz).2.2.2.1⟩)
  apply h.trans
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add_left (add_le_add cap (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 8))) 60)
    (by norm_num : (0:ℝ) ≤ 6.28))
  have hj := lift_q (rows_ok i).2
  push_cast at hj
  exact hj

end Psi1500Cert
end

section
namespace Psi1500Cert

open Real Complex Finset Band2500 Band2500.Cert

private theorem qle {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h

private def bottom (k : ℕ) : ℚ := 1000*(4/3)^k
private def top (k : ℕ) : ℚ := min (bottom (k+1)) 1e20
private def lc (k : ℕ) : ℚ := 6.907756+(k+1)*0.287683
private def gap (k : ℕ) : ℚ := min 0.021 (1/(6.36*(lc k-2.4)))
private def allowance (k : ℕ) : ℚ :=
  ∑ i : Fin 13, if top k ≤ (schedule i).t then dq i else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap_check (k : Fin 137) :
    -1500 * gap k.val < radix ∧
    (2.000001 / bottom k.val) * (expHi (-1500*gap k.val) / (0.022-gap k.val))
      ≤ allowance k.val := by
  fin_cases k <;> decide +kernel

private theorem exp_floor : Real.exp (-33) ≤ 5e-15 := by
  have h := le_expHi (-33) (by decide)
  have n : expHi (-33) ≤ 5e-15 := by decide +kernel
  have nn := qle n
  push_cast at h nn
  exact h.trans nn

private theorem hlog_base : Real.log (1000:ℝ) ≤ 6.907756 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (expLo_le 6.907756)
  exact_mod_cast (show (1000:ℚ) ≤ expLo 6.907756 by decide +kernel)

private theorem hlog_step : Real.log (4/3:ℝ) ≤ 0.287683 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  apply le_trans _ (expLo_le 0.287683)
  have n := qle (show (4/3:ℚ) ≤ expLo 0.287683 by decide +kernel)
  push_cast at n
  exact n

private theorem bottom_pos (k : ℕ) : 0 < (bottom k:ℝ) := by unfold bottom; push_cast; positivity

private theorem locate (t : ℝ) (ht : 1000 < t) (hm : t ≤ (10^20:ℝ)) :
    ∃ k : Fin 137, (bottom k.val:ℝ) < t ∧ t ≤ (top k.val:ℝ) := by
  have hi : t ≤ (bottom 137:ℝ) := hm.trans (by exact_mod_cast (show (10^20:ℚ) ≤ bottom 137 by decide +kernel))
  let P (n : ℕ) := t ≤ (bottom n:ℝ)
  have ex : ∃ n, P n := ⟨137,hi⟩
  let n := Nat.find ex
  have hn : n ≤ 137 := Nat.find_min' ex hi
  have hpos : 0 < n := by
    by_contra! h
    have e : n = 0 := by omega
    have hval : P n := Nat.find_spec ex
    rw [e] at hval
    exact (not_le_of_gt ht) (by simpa [P,bottom] using hval)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have cap : t ≤ (bottom (k+1):ℝ) := by
    change P k.succ
    rw [← hk]
    exact Nat.find_spec ex
  have low : ¬ P k := Nat.find_min ex (by change k < n; omega)
  refine ⟨⟨k,by omega⟩,lt_of_not_ge low,?_⟩
  change t ≤ (min (bottom (k+1)) 1e20:ℚ)
  rw [Rat.cast_min]
  exact le_min cap (by norm_num at hm ⊢; exact hm)

private theorem gap_lower {k : ℕ} {t : ℝ} (ht : 1000 < t) (hup : t ≤ (top k:ℝ)) :
    (gap k:ℝ) ≤ Band2500.eta t := by
  have upper : t ≤ (bottom (k+1):ℝ) := hup.trans (by exact_mod_cast (min_le_left (bottom (k+1)) (1e20:ℚ)))
  have hp : 0 < t := by linarith
  have lg : Real.log t ≤ (lc k:ℝ) := by
    apply (Real.log_le_log hp upper).trans
    unfold bottom lc
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg (k+1):0≤((k+1:ℕ):ℝ))
    push_cast at this ⊢
    linarith [hlog_base]
  have llo : 2.4 < Real.log t := by
    apply (Real.lt_log_iff_exp_lt hp).mpr
    have h3 : Real.exp 3 < 27 := by
      rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (3:ℕ) ≠ 0)).trans_le (by norm_num)
    linarith [Real.exp_lt_exp.mpr (by norm_num : (2.4:ℝ)<3)]
  have small : (gap k:ℝ) ≤ 1/(6.36*((lc k:ℝ)-2.4)) := by
    have h := qle (show gap k ≤ 1/(6.36*(lc k-2.4)) from min_le_right _ _)
    push_cast at h
    exact h
  unfold Band2500.eta
  exact small.trans (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem point_weight {t β : ℝ} (ht : 1000 < t) (hmax : t ≤ (10^20:ℝ))
    (hβ : β ≤ 1 - Band2500.eta t) :
    Real.exp (-1500*(1-β))*Band2500.kernel t ≤ 5e-15*Band2500.kernel t +
     max (β-0.978) 0 * (∑ i : Fin 13, if t ≤ T i then d i else 0) := by
  obtain ⟨k,hl,hu⟩ := locate t ht hmax
  let g : ℝ := gap k.val
  have gsmall : g ≤ 0.021 := by
    have h := qle (show gap k.val ≤ 0.021 from min_le_left _ _)
    push_cast at h
    exact h
  have hd : 0 < 0.022-g := by linarith
  have ch := StageTwoBand.exp_chord (L := 1500) (η := g) (d := 0.022-g) (β := β)
    (by norm_num) hd (hβ.trans (sub_le_sub_left (gap_lower ht hu) 1))
  rw [show g+(0.022-g) = 0.022 by ring,
      show β-(1-g-(0.022-g))=β-0.978 by ring] at ch
  rw [show (-1500:ℝ)*0.022 = -33 by norm_num] at ch
  have hp : 0 < t := by linarith
  have wk : 0 ≤ kernel t := by unfold kernel; positivity
  have wle : kernel t ≤ 2.000001/(bottom k.val:ℝ) := by
    apply (min_le_left _ _).trans
    apply div_le_div₀ (by positivity) (by norm_num) (bottom_pos _) hl.le
  have ex := le_expHi (-1500*gap k.val) (gap_check k).1
  push_cast at ex
  have ck : kernel t * (Real.exp (-1500*g)/(0.022-g)) ≤ (allowance k.val:ℝ) := by
    apply (mul_le_mul wle (div_le_div_of_nonneg_right ex hd.le)
      (div_nonneg (Real.exp_pos _).le hd.le) (div_nonneg (by norm_num) (bottom_pos _).le)).trans
    have h := qle (gap_check k).2
    push_cast at h
    exact h
  have ab : (allowance k.val:ℝ) ≤ ∑ i : Fin 13, if t ≤ T i then d i else 0 := by
    unfold allowance
    push_cast
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h h' h'
    · rfl
    · exfalso
      apply h'
      rw [← t_cast]
      exact hu.trans (by exact_mod_cast h)
    · exact d_nonneg i
    · rfl
  calc
    _ ≤ (Real.exp (-33) + Real.exp (-1500*g)/(0.022-g) * max (β-0.978) 0) * kernel t :=
      mul_le_mul_of_nonneg_right ch wk
    _ = Real.exp (-33)*kernel t + max (β-0.978) 0 * (kernel t*(Real.exp (-1500*g)/(0.022-g))) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right exp_floor wk)
      (mul_le_mul_of_nonneg_left (ck.trans ab) (le_max_right _ _))

end Psi1500Cert
end

section
open Finset
namespace PsiFinishGlue

theorem middle_zero_sum_of_point
    (point_weight : ∀ {t β : ℝ}, 1000 < t → t ≤ (10^20:ℝ) → β ≤ 1 - Band2500.eta t →
      Real.exp (-1500*(1-β))*Band2500.kernel t ≤ 5e-15*Band2500.kernel t + max (β-0.978) 0 * (∑ i : Fin 13, if t ≤ Psi1500Cert.T i then Psi1500Cert.d i else 0)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ (10^20:ℝ) ∧ riemannZeta z=0) :
    (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-1500*(1-z.re))*Band2500.kernel z.im) ≤ 4.7e-10 := by
  classical
  let n (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z
  let residual (z : ℂ) := n z * max (z.re-0.978) 0
  let P (i : Fin 13) (z : ℂ) := z.im ≤ Psi1500Cert.T i
  have h := PsiFinishTools.weighted_prefix_bound S (univ : Finset (Fin 13))
    (fun z => n z * Real.exp (-1500*(1-z.re)) * Band2500.kernel z.im)
    (fun z => n z * Band2500.kernel z.im) residual (5e-15:ℝ) Psi1500Cert.d Psi1500Cert.J P
    (by norm_num) (fun i _ => Psi1500Cert.d_nonneg i)
    (fun z hzm => by
      obtain ⟨hre,hre',hlo,hhi,hζ⟩ := hs z hzm
      have him : 0 ≤ z.im := by linarith
      have hg := Band2500.high_gap hre hre' hζ (by simpa only [abs_of_nonneg him] using hlo.le)
      rw [abs_of_nonneg him] at hg
      have hβ : z.re ≤ 1 - Band2500.eta z.im := by dsimp [Band2500.eta]; linarith only [hg]
      have hh := point_weight (β:=z.re) hlo hhi hβ
      have hm := mul_le_mul_of_nonneg_left hh (by dsimp [n]; positivity : 0 ≤ n z)
      dsimp only [residual,P]; linarith only [hm])
    (PsiFinishTools.middle_kernel_sum S hs)
    (fun i _ => Psi1500Cert.moment_row i (S.filter (P i)) (fun z hz => by
      obtain ⟨hS,hit⟩ := mem_filter.mp hz
      obtain ⟨h0,h1,him,_,hζ⟩ := hs z hS
      exact ⟨h0,h1,him,hit,hζ⟩))
  change (∑ z ∈ S, n z * Real.exp (-1500*(1-z.re)) * Band2500.kernel z.im) ≤ _
  linarith only [h,Psi1500Cert.budget]

end PsiFinishGlue
end

section
open Finset
theorem PsiFinishGlue.middle_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ (10^20:ℝ) ∧ riemannZeta z=0) :
    (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-1500*(1-z.re))*Band2500.kernel z.im) ≤ 4.7e-10 :=
  PsiFinishGlue.middle_zero_sum_of_point (fun ht hhi hβ => Psi1500Cert.point_weight ht hhi hβ) S hs
end

section
namespace Goldbach8feEnds
open Real Complex Finset

abbrev δ : ℝ := Band2500.δ
abbrev A : ℝ := Band2500.A
abbrev V : ℝ := 10^40

noncomputable abbrev kernel := Band2500.kernel

noncomputable def term (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z : ℝ) * Real.exp (-1500*(1-z.re)) * kernel z.im

private theorem log10_bounds : 2 < Real.log 10 ∧ Real.log 10 < 2.303 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_five_lt_d9,Real.log_five_gt_d9]

private theorem exp55 : Real.exp (-(1500:ℝ)/55) ≤ 1/((2:ℝ)^36*10) := by
  have h : Real.log ((2:ℝ)^36*10) ≤ 1500/55 := by
    rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,log10_bounds.2]
  calc
    _ ≤ Real.exp (-Real.log ((2:ℝ)^36*10)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]

private theorem exp45 : Real.exp (-(1500:ℝ)/45) ≤ 1/(2:ℝ)^46 := by
  have h : Real.log ((2:ℝ)^46) ≤ 1500/45 := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp (-Real.log ((2:ℝ)^46)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]

theorem low_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 1000 ∧ riemannZeta z = 0) :
    (∑ z ∈ S,term z) ≤ 5e-11 := by
  have count := Band2500.positive_count (by norm_num : (1000:ℝ) ≤ 1000) S hs
  have logt : Real.log 1000 ≤ 7 := by
    rw [show (1000:ℝ)=10^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log10_bounds.2]
  have pt (z : ℂ) (hz : z ∈ S) :
      term z ≤ (analyticOrderNatAt riemannZeta z : ℝ)*3.2e-14 := by
    obtain ⟨h0,h1,hi,h1000,hzero⟩ := hs z hz
    unfold term
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hk : 0 ≤ kernel z.im := le_min (by positivity) (by positivity)
    by_cases h100 : z.im ≤ 100
    · have g := (explicit_zero_free_region h0 h1 hzero).2 (by rwa [abs_of_pos hi])
      have lg : Real.log 100 ≤ (4.606:ℝ) := by
        rw [show (100:ℝ)=10^2 by norm_num,Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith [log10_bounds.2]
      have gg : (1/45:ℝ) ≤ 1/(9.68*Real.log 100) :=
        one_div_le_one_div_of_le (by positivity) (by linarith only [lg])
      have hh := Band2500Aux.zeta_height_gt_four h0 h1 hzero
      rw [abs_of_pos hi] at hh
      have hh' : kernel z.im ≤ 2*A/4 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_left (by norm_num [A,δ,Band2500.δ,Band2500.A]) (by norm_num) hh.le)
      have e := (Real.exp_le_exp.mpr (show -1500*(1-z.re) ≤ -(1500:ℝ)/45 by linarith only [gg,g])).trans exp45
      exact (mul_le_mul e hh' hk (by positivity)).trans (by norm_num [A,δ,Band2500.δ,Band2500.A])
    · have gap := Band2500.low_gap h0 h1 hzero (by rwa [abs_of_pos hi])
      have hh' : kernel z.im ≤ 2*A/100 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_left (by norm_num [A,δ,Band2500.δ,Band2500.A]) (by norm_num) (le_of_not_ge h100))
      have e := (Real.exp_le_exp.mpr (show -1500*(1-z.re) ≤ -(1500:ℝ)/55 by linarith only [gap])).trans exp55
      exact (mul_le_mul e hh' hk (by positivity)).trans (by norm_num [A,δ,Band2500.δ,Band2500.A])
  have h := Finset.sum_le_sum pt
  rw [← Finset.sum_mul] at h
  linarith only [h,count,logt]

theorem zero_gap {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (ht' : |z.im| ≤ V) (hz : riemannZeta z = 0) : (1/600:ℝ) ≤ 1-z.re := by
  by_cases small : |z.im| ≤ 1000
  · exact le_trans (by norm_num : (1/600:ℝ) ≤ 1/55) (Band2500.low_gap hz0 hz1 hz small)
  have ht := le_of_not_ge small
  have gap := Band2500.high_gap hz0 hz1 hz ht
  have hpos : 0 < |z.im| := by linarith
  have logV : Real.log V ≤ 93 := by
    rw [show V = (10:ℝ)^40 by rfl,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log10_bounds.2]
  have lg : 2.4 < Real.log |z.im| := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<10^3) (by norm_num at ht ⊢; exact ht)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith [log10_bounds.1]
  exact (one_div_le_one_div_of_le (by positivity : 0 < 6.36*(Real.log |z.im|-2.4))
    (by linarith only [(Real.log_le_log hpos ht').trans logV] : 6.36*(Real.log |z.im|-2.4) ≤ 600)).trans gap

private theorem high_exp {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (ht : (10:ℝ)^20 < z.im) (ht' : z.im ≤ V) (hz : riemannZeta z = 0) :
    Real.exp (-1500*(1-z.re)) ≤ 1/8 := by
  have gap := zero_gap hz0 hz1 (by rwa [abs_of_pos (by linarith : 0 < z.im)]) hz
  have l8 : Real.log 8 ≤ (2.5:ℝ) := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith only [gap,l8])
    _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]

private noncomputable def T (j : ℕ) : ℝ := (10:ℝ)^20*2^j

private theorem t_large (j : ℕ) : (10:ℝ)^20 ≤ T j := by
  unfold T
  nlinarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

private theorem t_pos (j : ℕ) : 0 < T j := (by norm_num : (0:ℝ) < 10^20).trans_le (t_large j)

private theorem t_succ (j : ℕ) : T (j+1) = 2*T j := by
  unfold T
  rw [pow_succ]
  ring

private theorem shell_exp {z : ℂ} (j : ℕ) (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (ht : T j < z.im) (ht' : z.im ≤ T (j+1)) (hv : z.im ≤ V) (hz : riemannZeta z = 0) :
    Real.exp (-1500*(1-z.re)) ≤ (1/100:ℝ) * 2^j := by
  have hi := (t_pos j).trans ht
  have hL := (t_large j).trans_lt ht
  by_cases small : j < 4
  · have hti : (1000:ℝ) ≤ |z.im| := by rw [abs_of_pos hi]; linarith only [hL]
    have hg := Band2500.high_gap hz0 hz1 hz hti
    rw [abs_of_pos hi] at hg
    have hlog : Real.log z.im ≤ 50 := by
      have h := Real.log_le_log hi ht'
      rw [T,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow] at h
      push_cast at h
      have bj : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
      nlinarith only [h,log10_bounds.2,bj,
        mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : 0≤(j:ℝ)+1)]
    have hloglo : 2.4 < Real.log z.im := by
      have hh := Real.log_le_log (by norm_num : 0<(10:ℝ)^20) hL.le
      rw [Real.log_pow] at hh
      norm_num only [Nat.cast_ofNat] at hh
      linarith [log10_bounds.1]
    have hd : (1/310:ℝ) ≤ 1/(6.36*(Real.log z.im-2.4)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hlog])
    have l100 : Real.log 100 ≤ 4.606 := by
      rw [show (100:ℝ)=10^2 by norm_num,Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log10_bounds.2]
    calc
      _ ≤ Real.exp (-Real.log 100) := Real.exp_le_exp.mpr (by linarith only [l100,hd,hg])
      _ = 1/100 := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
      _ ≤ _ := by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  · have h : (2:ℝ)^4 ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (high_exp hz0 hz1 hL hv hz).trans (by norm_num at h ⊢; linarith only [h])

private theorem high_shell (j : ℕ) (hj : j < 67) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ T j < z.im ∧
      z.im ≤ T (j+1) ∧ z.im ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ S,term z) ≤ 1.5e-13*(1/2:ℝ)^j := by
  have hjpos := t_pos j
  have hj'pos := t_pos (j+1)
  have logT : Real.log (T (j+1)) ≤ 100 := by
    rw [T,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    have bj : (j:ℝ) ≤ 66 := by exact_mod_cast (show j ≤ 66 by omega)
    nlinarith only [log10_bounds.2,Real.log_two_lt_d9,bj,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by positivity : 0≤(j:ℝ)+1)]
  have count := Band2500.positive_count (T := T (j+1)) (by linarith [t_large (j+1)]) S
    (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1,(t_pos j).trans (hs z hz).2.2.1,(hs z hz).2.2.2.1,(hs z hz).2.2.2.2.2⟩)
  let K := 8*A^3/(δ^2*(T j)^3)
  have kpos : 0 ≤ K := by dsimp [K]; positivity
  have each (z : ℂ) (hz : z ∈ S) : term z ≤ (analyticOrderNatAt riemannZeta z : ℝ)*(((1/100)*(2:ℝ)^j)*K) := by
    obtain ⟨h0,h1,hlo,hhi,hv,he⟩ := hs z hz
    have hi := hjpos.trans hlo
    have hex := shell_exp j h0 h1 hlo hhi hv he
    have hk : 0 ≤ kernel z.im := le_min (by positivity) (by positivity)
    have hker : kernel z.im ≤ K := (min_le_right _ _).trans
      (div_le_div_of_nonneg_left (by norm_num [A,δ,Band2500.δ,Band2500.A]) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hjpos.le hlo.le 3) (by norm_num [δ])))
    unfold term
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hex hker hk (by positivity)) (Nat.cast_nonneg _)
  have h := sum_le_sum each
  rw [← sum_mul] at h
  have cnt := count.trans (mul_le_mul_of_nonneg_left logT (by positivity))
  rw [t_succ] at cnt
  have hmain := h.trans (mul_le_mul_of_nonneg_right cnt (by positivity))
  apply hmain.trans
  have eq : (1/2:ℝ)^j = 1/(2^j:ℝ) := by rw [div_pow,one_pow]
  dsimp only [K]
  rw [eq,T]
  have hp : 0 < (2:ℝ)^j := by positivity
  field_simp [A,δ,Band2500.δ,Band2500.A]
  norm_num [Band2500.δ]

theorem high_zero_sum (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (10:ℝ)^20 < z.im ∧ z.im ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ S,term z) ≤ 3e-13 := by
  classical
  let P (n : ℕ) := S.filter (fun z => z.im ≤ T n)
  have ind (n : ℕ) (hn : n ≤ 67) : (∑ z ∈ P n,term z) ≤
      3e-13*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero =>
      have hz : P 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hS,ht⟩ := mem_filter.mp hz
        exact (not_lt_of_ge (by simpa only [T,pow_zero,mul_one] using ht)) (hs z hS).2.2.1
      simp [hz]
    | succ n ih =>
      let B := (P (n+1)).filter (fun z => T n < z.im)
      have mono : T n ≤ T (n+1) := by rw [t_succ]; linarith [t_pos n]
      have split : P (n+1) = P n ∪ B := by
        ext z
        simp only [P,B,mem_filter,mem_union]
        constructor
        · rintro ⟨hS,hnext⟩; by_cases h : z.im ≤ T n
          · exact Or.inl ⟨hS,h⟩
          · exact Or.inr ⟨⟨hS,hnext⟩,lt_of_not_ge h⟩
        · rintro (⟨hS,h⟩ | ⟨h,_⟩)
          · exact ⟨hS,h.trans mono⟩
          · exact h
      have dis : Disjoint (P n) B := disjoint_left.mpr fun z h h' =>
        (not_lt_of_ge (mem_filter.mp h).2) (mem_filter.mp h').2
      rw [split,sum_union dis]
      have hb := high_shell n (by omega) B (by
        intro z hz
        obtain ⟨hm,hlo⟩ := mem_filter.mp hz
        obtain ⟨hS,hhi⟩ := mem_filter.mp hm
        exact ⟨(hs z hS).1,(hs z hS).2.1,hlo,hhi,(hs z hS).2.2.2.1,(hs z hS).2.2.2.2⟩)
      rw [pow_succ]
      linarith only [hb,ih (by omega),pow_pos (by norm_num : (0:ℝ)<1/2) n]
  have eq : P 67 = S := filter_eq_self.mpr fun z hz =>
    (hs z hz).2.2.2.1.trans (by norm_num [V,T])
  have h := ind 67 (by omega)
  rw [eq] at h
  exact h.trans (by nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) 67])

end Goldbach8feEnds
end

section
namespace PsiFinishAssembly
open Real Complex Finset
open scoped ComplexConjugate
open Band2500 (A δ V kernel)

noncomputable def term (H : ℝ) (z : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-H*(1-z.re))*kernel z.im

abbrev LowBudget (H B : ℝ) : Prop := ∀ S : Finset ℂ,
  (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im ≤ 1000 ∧ riemannZeta z = 0) →
  (∑ z ∈ S, term H z) ≤ B

abbrev MidBudget (H B : ℝ) : Prop := ∀ S : Finset ℂ,
  (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 1000 < z.im ∧ z.im ≤ (10^20:ℝ) ∧ riemannZeta z = 0) →
  (∑ z ∈ S, term H z) ≤ B

abbrev HighBudget (H B : ℝ) : Prop := ∀ S : Finset ℂ,
  (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (10^20:ℝ) < z.im ∧ z.im ≤ V ∧ riemannZeta z = 0) →
  (∑ z ∈ S, term H z) ≤ B

noncomputable def endpointTerm (H : ℝ) (ρ : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.exp (-H * (1 - ρ.re)) *
    min (A / |ρ.im|) (4 * A^3 / (δ^2 * |ρ.im|^3)))

private theorem kernel_bound {H x y : ℝ} {ρ : ℂ} (hx : 0 < x)
    (hL : H ≤ Real.log x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hb : 0 < ρ.re) (hb' : ρ.re < 1) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      min ((y + δ*x + δ*x)^ρ.re / |ρ.im|)
        (4*(y + δ*x + δ*x)^(ρ.re+2) / ((δ*x)^2 * |ρ.im|^3)) ≤
      endpointTerm H ρ * x := by
  let e := Real.exp (-H * (1 - ρ.re))
  have hA : (1:ℝ) ≤ A := by norm_num [A,δ]
  have hAp : 0 < A := by linarith
  have hs : 0 ≤ y + δ*x + δ*x := by positivity
  have hbase : y + δ*x + δ*x ≤ A*x := by unfold A; linarith
  have hxpow : x ^ ρ.re ≤ e*x := by
    rw [Real.rpow_def_of_pos hx]
    conv_rhs => arg 2; rw [← Real.exp_log hx]
    rw [show e = Real.exp (-H*(1-ρ.re)) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hb'.le)]
  have hpow : (y+δ*x+δ*x)^ρ.re ≤ A*(e*x) := calc
    _ ≤ (A*x)^ρ.re := Real.rpow_le_rpow hs hbase hb.le
    _ = A^ρ.re * x^ρ.re := Real.mul_rpow hAp.le hx.le
    _ ≤ A*(e*x) := mul_le_mul
      (by simpa using Real.rpow_le_rpow_of_exponent_le hA hb'.le)
      hxpow (Real.rpow_nonneg hx.le _) hAp.le
  have hp2 : (y+δ*x+δ*x)^(ρ.re+2) ≤ A*(e*x)*(A*x)^2 := by
    have hs' : 0 < y+δ*x+δ*x := by positivity
    rw [Real.rpow_add hs', Real.rpow_two]
    exact mul_le_mul hpow (pow_le_pow_left₀ hs hbase 2) (sq_nonneg _)
      (by dsimp [e]; positivity)
  have step1 : (y+δ*x+δ*x)^ρ.re / |ρ.im| ≤ e*x * (A / |ρ.im|) := by
    calc _ ≤ _ := div_le_div_of_nonneg_right hpow (abs_nonneg _)
         _ = _ := by ring
  have step2 : 4*(y+δ*x+δ*x)^(ρ.re+2) / ((δ*x)^2*|ρ.im|^3) ≤
      e*x*(4*A^3/(δ^2*|ρ.im|^3)) := by
    calc _ ≤ (4*(A*(e*x)*(A*x)^2))/((δ*x)^2*|ρ.im|^3) :=
           div_le_div_of_nonneg_right (by linarith only [hp2]) (by positivity)
         _ = _ := by
           by_cases ht : ρ.im = 0
           · simp [ht]
           · field_simp [hx.ne', abs_ne_zero.mpr ht, show δ ≠ 0 by norm_num [Band2500.δ]]

  have he : 0 ≤ e*x := by dsimp [e]; positivity
  have hm := min_le_min step1 step2
  rw [← mul_min_of_nonneg _ _ he] at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))
  change _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (e * _) * x
  convert hh using 1
  ring

theorem endpoint_double (H : ℝ) {z : ℂ} (hz : 0 ≤ z.im) : 2*endpointTerm H z = term H z := by
  unfold endpointTerm term Band2500.kernel
  rw [abs_of_nonneg hz]
  have h : (2:ℝ)*min (A/z.im) (4*A^3/(δ^2*z.im^3)) = min (2*A/z.im) (8*A^3/(δ^2*z.im^3)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  change _ = _*(Real.exp _)*min (2*A/z.im) (8*A^3/(δ^2*z.im^3))
  rw [← h]
  ring

theorem endpoint_sum {H Blo Bmid Bhi : ℝ} (hL : LowBudget H Blo) (hM : MidBudget H Bmid) (hH : HighBudget H Bhi) (Z : Finset ℂ)
    (hZ : ∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ Z, endpointTerm H z) ≤ Blo+Bmid+Bhi := by
  classical
  let Zpos : Finset ℂ := Z.filter (fun ρ => 0 < ρ.im)
  let Zneg : Finset ℂ := Z.filter (fun ρ => ρ.im < 0)
  have hZ_split : ∑ ρ ∈ Z, endpointTerm H ρ = 2 * ∑ ρ ∈ Zpos, endpointTerm H ρ := by
    have hdisj : Disjoint Zpos Zneg := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith
    have hunion : Z = Zpos ∪ Zneg := by
      ext ρ
      simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        obtain ⟨h0, h1, -, hz⟩ := (hZ ρ).mp hρ
        have h4 := Band2500Aux.zeta_height_gt_four h0 h1 hz
        rcases lt_or_gt_of_ne (show ρ.im ≠ 0 by intro he; rw [he, abs_zero] at h4; linarith) with hn | hp
        · exact Or.inr ⟨hρ, hn⟩
        · exact Or.inl ⟨hρ, hp⟩
      · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
    have hneg_eq : ∑ ρ ∈ Zneg, endpointTerm H ρ = ∑ ρ ∈ Zpos, endpointTerm H ρ := by
      refine Finset.sum_bij (fun ρ _ => conj ρ) ?_ ?_ ?_ ?_
      · intro ρ hρ
        simp only [Zneg, Zpos, Finset.mem_filter] at hρ ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ ρ).mp hρ.1
        refine ⟨(hZ (conj ρ)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hρ.2⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro a _ b _ hab; simpa using congrArg conj hab
      · intro b hb
        simp only [Zneg, Zpos, Finset.mem_filter] at hb ⊢
        obtain ⟨h0, h1, hTρ, hz⟩ := (hZ b).mp hb.1
        refine ⟨conj b, ⟨(hZ (conj b)).mpr ⟨by simpa using h0, by simpa using h1, by simpa using hTρ, ?_⟩,
          by simpa using hb.2⟩, Complex.conj_conj b⟩
        rw [riemannZeta_conj, hz, map_zero]
      · intro ρ hρ
        simp only [Zneg, Finset.mem_filter] at hρ
        obtain ⟨h0, h1, -, -⟩ := (hZ ρ).mp hρ.1
        dsimp [endpointTerm]
        rw [Band2500Aux.analyticOrderNatAt_zeta_conj h1]
        simp only [abs_neg]
    rw [hunion, Finset.sum_union hdisj, hneg_eq, two_mul]
  let Zlow := Zpos.filter (fun ρ => ρ.im ≤ 1000)
  let Zmid := Zpos.filter (fun ρ => 1000 < ρ.im ∧ ρ.im ≤ (10^20:ℝ))
  let Zhi := Zpos.filter (fun ρ => (10^20:ℝ) < ρ.im)
  have hZpos_split : ∑ ρ ∈ Zpos, term H ρ =
      (∑ ρ ∈ Zlow, term H ρ) + (∑ ρ ∈ Zmid, term H ρ) + (∑ ρ ∈ Zhi, term H ρ) := by
    have hd1 : Disjoint Zlow Zmid := by
      rw [Finset.disjoint_filter]; intro ρ _ h1 h2; linarith [h2.1]
    have hd2 : Disjoint (Zlow ∪ Zmid) Zhi := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h1⟩ | ⟨_, _, h1⟩ <;> linarith [(by norm_num : (1000:ℝ) < 10^20), h2.2]
    have hu : Zpos = (Zlow ∪ Zmid) ∪ Zhi := by
      ext ρ
      simp only [Zlow, Zmid, Zhi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hρ
        by_cases h1 : ρ.im ≤ 1000
        · exact Or.inl (Or.inl ⟨hρ, h1⟩)
        · by_cases h2 : ρ.im ≤ (10^20:ℝ)
          · exact Or.inl (Or.inr ⟨hρ, lt_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hρ, lt_of_not_ge h2⟩
      · rintro ((⟨hρ, _⟩ | ⟨hρ, _⟩) | ⟨hρ, _⟩) <;> exact hρ
    rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
  have low := hL Zlow (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,pos⟩ := mem_filter.mp hp
    exact ⟨((hZ z).mp mem).1,((hZ z).mp mem).2.1,pos,hi,((hZ z).mp mem).2.2.2⟩)
  have mid := hM Zmid (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,_⟩ := mem_filter.mp hp
    exact ⟨((hZ z).mp mem).1,((hZ z).mp mem).2.1,hi.1,hi.2,((hZ z).mp mem).2.2.2⟩)
  have high := hH Zhi (fun z hz => by
    obtain ⟨hp,hi⟩ := mem_filter.mp hz
    obtain ⟨mem,pos⟩ := mem_filter.mp hp
    obtain ⟨h0,h1,ht,hzeta⟩ := (hZ z).mp mem
    exact ⟨h0,h1,hi,(abs_of_pos pos ▸ ht),hzeta⟩)
  rw [hZ_split,mul_sum,sum_congr rfl (fun z hz => endpoint_double H (mem_filter.mp hz).2.le),hZpos_split]
  linarith only [low,mid,high]


abbrev DecayComparison : Prop := ∀ (L : ℝ) (z : ℂ), 1500 ≤ L → L ≤ 3000 →
  0 < z.re → z.re < 1 → |z.im| ≤ V → riemannZeta z = 0 →
  L*Real.exp (-L*(1-z.re)) ≤ 1500*Real.exp (-1500*(1-z.re))

theorem spectrum_of_1500 {L Blo Bmid Bhi : ℝ} (hL : 1500 ≤ L) (hU : L ≤ 3000)
    (hcomp : DecayComparison) (hlo : LowBudget 1500 Blo) (hmid : MidBudget 1500 Bmid)
    (hhi : HighBudget 1500 Bhi) (hbudget : 1500*(Blo+Bmid+Bhi) ≤ 8.5e-7)
    (Z : Finset ℂ) (hZ : ∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ V ∧ riemannZeta z = 0) :
    (∑ z ∈ Z, endpointTerm L z) ≤ 8.5e-7/L := by
  apply (le_div_iff₀ (by linarith : 0<L)).2
  have hm : (∑ z ∈ Z, endpointTerm L z)*L ≤ (∑ z ∈ Z, endpointTerm 1500 z)*1500 := by
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum (fun z hz => ?_)
    obtain ⟨hb,hb',ht,hζ⟩ := (hZ z).mp hz
    have hc := hcomp L z hL hU hb hb' ht hζ
    let coeff := (analyticOrderNatAt riemannZeta z : ℝ) *
      min (A/|z.im|) (4*A^3/(δ^2*|z.im|^3))
    have hcoeff : 0 ≤ coeff := by
      dsimp [coeff]
      apply mul_nonneg (Nat.cast_nonneg _)
      exact le_min (by positivity) (by positivity)
    convert mul_le_mul_of_nonneg_right hc hcoeff using 1 <;> unfold endpointTerm <;> dsimp [coeff] <;> ring
  have hb := endpoint_sum hlo hmid hhi Z hZ
  exact hm.trans ((mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ)≤1500)).trans (by rw [mul_comm]; exact hbudget))


theorem lower_of_spectral_budget {x : ℝ} (hx0 : 0 < x) (hlo : 1500 ≤ Real.log x) (hU : Real.log x ≤ 3000)
    (hmass : ∀ Z : Finset ℂ, (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ V ∧ riemannZeta z = 0) →
      (∑ z ∈ Z, endpointTerm (Real.log x) z) ≤ 8.5e-7 / Real.log x) :
    -(875e-9*x/Real.log x) ≤ Chebyshev.psi x-x := by
  have logV : Real.log V ≤ 93 := by
    rw [show V = (10:ℝ)^40 from rfl,Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have xx : 10^42 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hx0).mp
    rw [Real.log_pow,Real.log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  let h := δ*x
  have hh : 0 < h := by dsimp [h,δ]; positivity
  have bound (y : ℝ) (hy : 2 ≤ y) (hyx : y ≤ x) :
      |ThetaTail.smoothedPsi y h-(y+h)| ≤ (8e-25+8.5e-7/Real.log x)*x := by
    obtain ⟨Z,hZ,hE⟩ := ThetaTail.smoothed_explicit_bound hy hh (by norm_num [V] : 3 ≤ V)
    have z := hmass Z hZ
    have sum := sum_le_sum (s := Z) (fun ρ hρ => kernel_bound hx0 (le_refl (Real.log x)) (by linarith : 0 ≤ y) hyx
      ((hZ ρ).mp hρ).1 ((hZ ρ).mp hρ).2.1)
    rw [← sum_mul] at sum
    have size : y+h+h ≤ A*x := by dsimp [h,A]; linarith
    have sq := pow_le_pow_left₀ (by linarith : 0 ≤ y+h+h) size 2
    have prod := mul_le_mul sq (show Real.log V+5 ≤ 98 by linarith)
      (show 0 ≤ Real.log V+5 by have h := Real.log_nonneg (by norm_num [V] : 1 ≤ V); linarith) (sq_nonneg _)
    have trunc : 2*(2*(y+h+h)^2*(Real.log V+5)/V+4*(y+h+h))/h ≤ 8e-25*x := by
      rw [div_le_iff₀ hh]
      have div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ) ≤ 2)) (by norm_num [V] : 0 ≤ V)
      have xx' := mul_le_mul_of_nonneg_right xx hx0.le
      dsimp [h,A,δ,V] at size div ⊢
      nlinarith only [div,size,xx',sq_nonneg x]
    exact (hE.trans (add_le_add trunc (sum.trans (mul_le_mul_of_nonneg_right z hx0.le)))).trans_eq (by ring)
  have hylo : 2 ≤ x-2*h := by dsimp [h,Band2500.δ]; linarith

  have l := (abs_le.mp (bound (x-2*h) hylo (by linarith))).1
  have lower := (ThetaTail.smoothed_sandwich (x-2*h) hh).2
  rw [show x-2*h+h+h=x by ring] at lower
  have hLp : 0 < Real.log x := by linarith only [hlo]
  have hcoeff : (8e-25 + δ) + 8.5e-7/Real.log x ≤ 875e-9/Real.log x := by
    rw [le_div_iff₀ hLp,add_mul,div_mul_cancel₀ _ hLp.ne']
    dsimp only [Band2500.δ]
    linarith only [hU]
  have hscale := mul_le_mul_of_nonneg_right hcoeff hx0.le
  have lp := l.trans (sub_le_sub_right lower (x-2*h+h))
  calc
    _ = -((875e-9/Real.log x)*x) := by ring
    _ ≤ -(((8e-25+δ)+8.5e-7/Real.log x)*x) := neg_le_neg hscale
    _ = -((8e-25+8.5e-7/Real.log x)*x)-h := by dsimp only [h]; ring
    _ ≤ (Chebyshev.psi x-(x-2*h+h))-h := sub_le_sub_right lp h
    _ = _ := by ring

theorem lower_from_1500 {x Blo Bmid Bhi : ℝ} (hx : 0 < x) (hL : 1500 ≤ Real.log x) (hU : Real.log x ≤ 3000)
    (hcomp : DecayComparison) (hlo : LowBudget 1500 Blo) (hmid : MidBudget 1500 Bmid)
    (hhi : HighBudget 1500 Bhi) (hbudget : 1500*(Blo+Bmid+Bhi) ≤ 8.5e-7) :
    -(875e-9*x/Real.log x) ≤ Chebyshev.psi x-x :=
  lower_of_spectral_budget hx hL hU (spectrum_of_1500 hL hU hcomp hlo hmid hhi hbudget)

end PsiFinishAssembly
end
end GoldbachPsi1500

open GoldbachPsi1500 in
theorem Conjectures.Cuts.Task8fe25714b63de2437f183bdc : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hL hU
  have hcomp : PsiFinishAssembly.DecayComparison := fun L z hlo _ hz0 hz1 ht hz =>
    PsiFinishTools.scale_exp hlo (Goldbach8feEnds.zero_gap hz0 hz1 ht hz)
  exact PsiFinishAssembly.lower_from_1500 ((by norm_num : (0:ℝ)<10^19).trans_le hx) hL hU
    hcomp (Blo := 5e-11) (Bmid := 4.7e-10) (Bhi := 3e-13)
    Goldbach8feEnds.low_zero_sum PsiFinishGlue.middle_zero_sum Goldbach8feEnds.high_zero_sum
    (by norm_num)
