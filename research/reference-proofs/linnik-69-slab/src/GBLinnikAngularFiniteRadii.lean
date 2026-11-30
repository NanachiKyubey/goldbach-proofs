import GBLinnikAngularShiftCert
import Mathlib.Data.Nat.Sqrt

open Finset Function
namespace GBLinnikAngularFiniteRadii
open GBLinnikAngularRotationFixed GBLinnikAngularShiftCert

def w3 (K m : ℕ) : ℕ :=
  if m=1 ∨ m=K then 1 else if m=2 ∨ m+1=K then 2 else 3

def rotation (q : ℕ) : List (ℤ × ℤ) :=
  (List.replicate q ()).scanl (fun z _ => step (approx q) z) ((scale:ℤ),0)

private theorem scan_rotation (q n k : ℕ) (z : ℤ × ℤ) (hk : k≤n) :
    ((List.replicate n ()).scanl (fun z _ => step (approx q) z) z)[k]! =
      ((step (approx q))^[k]) z := by
  induction n generalizing z k with
  | zero => have : k=0 := by omega
            subst k
            rfl
  | succ n ih =>
    cases k with
    | zero => simp [List.replicate_succ, List.scanl]
    | succ k =>
       rw [List.replicate_succ,List.scanl_cons]
       change ((List.replicate n ()).scanl (fun z _ => step (approx q) z) (step (approx q) z))[k]! = _
       rw [ih _ _ (by omega), Function.iterate_succ_apply]

private theorem iterate_run (q k : ℕ) :
    ((step (approx q))^[k]) ((scale:ℤ),0) = run q k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem rotation_eq (q k : ℕ) (hk : k≤q) : (rotation q)[k]! = run q k :=
  (scan_rotation q q k _ hk).trans (iterate_run q k)

def xy (K q a : ℕ) : ℤ × ℤ :=
  let tab := (rotation q).toArray
  ((Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (tab[(a*2^(i+1))%q]!).1,
   (Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (tab[(a*2^(i+1))%q]!).2)

def denom (K : ℕ) : ℕ := 3*(K-2)*scale

theorem coord_weight (K : ℕ) (i : Fin K) :
    GBLinnikWeights.weight K i = ((w3 K (i.val+1):ℕ):ℝ)/(3*((K-2:ℕ):ℝ)) := by
  unfold GBLinnikWeights.weight GBLinnikWeights.wf w3
  split_ifs <;> push_cast <;> ring

theorem exact_xy {K q a : ℕ} (hq : 0<q) (hK : 4≤K) :
    shiftApprox K q a = ⟨((xy K q a).1:ℝ)/denom K,((xy K q a).2:ℝ)/denom K⟩ := by
  have hs : (scale:ℝ) ≠ 0 := by norm_num [scale]
  have hL : (((K-2:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (show K-2≠0 by omega)
  have hrun (i : ℕ) : ((rotation q).toArray)[(a*2^(i+1))%q]! =
      run q ((a*2^(i+1))%q) := by
    simpa using rotation_eq q _ (Nat.mod_lt _ hq).le
  apply Complex.ext
  · simp only [shiftApprox,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      asComplex,zero_mul,sub_zero,coord_weight,xy,hrun,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      denom,Nat.cast_mul,Nat.cast_ofNat,←Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp
  · simp only [shiftApprox,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      asComplex,zero_mul,add_zero,coord_weight,xy,hrun,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      denom,Nat.cast_mul,Nat.cast_ofNat,←Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp

/-- sqrt plus one is outward, including perfect squares. The offset is c/5. -/
def rad (K q a c : ℕ) : ℚ :=
  let (x,y) := xy K q a
  let X := (5*x-(c:ℤ)*(denom K:ℤ)).natAbs
  let Y := (5*y).natAbs
  ((Nat.sqrt (X^2+Y^2)+1:ℕ):ℚ)/(5*(denom K:ℚ)) + 8*(q:ℚ)/scale

theorem rad_sound {K q a c : ℕ} (hK : 4≤K) (hq : 3≤q) (hQ : q≤2000) :
    ‖GBLinnikCircle.shiftSpectrum K ((a:ℝ)/q)-(((c:ℝ)/5:ℝ):ℂ)‖ ≤ (rad K q a c : ℝ) := by
  apply radius_of_approx hK hq hQ (((c:ℝ)/5:ℝ):ℂ) (R := (rad K q a c : ℝ))
  rw [exact_xy (by omega) hK]
  let X := (5*(xy K q a).1-(c:ℤ)*(denom K:ℤ)).natAbs
  let Y := (5*(xy K q a).2).natAbs
  let D := (denom K:ℝ)
  have hp : 0<D := by unfold D denom scale; exact_mod_cast (show 0<3*(K-2)*2^48 from Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by decide))
  have hX : (X:ℝ)^2 = (5*((xy K q a).1:ℝ)-(c:ℝ)*D)^2 := by
    simp [X,D,sq_abs]
  have hY : (Y:ℝ)^2 = (5*((xy K q a).2:ℝ))^2 := by
    simp [Y,mul_pow,sq_abs]
  have ht := Nat.lt_succ_sqrt' (X^2+Y^2)
  have ht' : (X:ℝ)^2+(Y:ℝ)^2≤((Nat.sqrt (X^2+Y^2):ℝ)+1)^2 := by exact_mod_cast ht.le
  have hh : ‖(⟨((xy K q a).1:ℝ)/denom K,((xy K q a).2:ℝ)/denom K⟩ : ℂ)-(((c:ℝ)/5:ℝ):ℂ)‖ ≤
      ((Nat.sqrt (X^2+Y^2):ℝ)+1)/(5*D) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero]
    rw [hX,hY] at ht'
    simp only [← pow_two]
    change (((xy K q a).1:ℝ)/D-(c:ℝ)/5)^2+(((xy K q a).2:ℝ)/D)^2 ≤ _
    rw [show ((xy K q a).1:ℝ)/D-(c:ℝ)/5 =
        (5*((xy K q a).1:ℝ)-(c:ℝ)*D)/(5*D) by field_simp [hp.ne'],
        show ((xy K q a).2:ℝ)/D = (5*((xy K q a).2:ℝ))/(5*D) by field_simp [hp.ne']]
    rw [div_pow,div_pow,← add_div,div_pow]
    exact div_le_div_of_nonneg_right ht' (sq_nonneg (5*D))
  simpa [rad,X,Y,D,add_comm] using add_le_add_right hh (8*(q:ℝ)/scale)

end GBLinnikAngularFiniteRadii
