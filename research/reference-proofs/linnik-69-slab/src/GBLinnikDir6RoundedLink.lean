import GBLinnikDir6Rounded
import GBLinnikGateFreeMomentGeneral
import GBLinnikPureDir7FP

namespace GBLinnikDir6
open GBLinnikGateFree

private theorem pairs_eq (u : List ℕ) : pairs u=pairSums u := by
  match u with
  | [] => rfl
  | [_] => rfl
  | a::b::xs => simp only [pairs,pairSums,pairs_eq xs]

private theorem pair_le {a b : List ℕ} {d e : ℕ}
    (h : List.Forall₂ (fun a b => a*d≤b*e) a b) :
    List.Forall₂ (fun a b => a*d≤b*e) (pairSums a) (pairSums b) := by
  cases h with
  | nil => exact .nil
  | cons h hT =>
    cases hT with
    | nil => exact .nil
    | cons h' hT =>
      refine .cons ?_ (pair_le hT)
      simp only [Nat.add_mul]
      exact Nat.add_le_add h h'

private theorem step_aux_le (w a b : List ℕ) (e : ℕ)
    (h : List.Forall₂ (fun a b => a*scale≤b*e) a b) :
    List.Forall₂ (fun a b => a*scale≤b*(e*scale)) (List.zipWith (·*·) w a)
      (List.zipWith (fun u x => up (u*x) scale) w b) := by
  induction w generalizing a b with
  | nil => exact .nil
  | cons w ws ih =>
    cases h with
    | nil => exact .nil
    | @cons a b as bs hab hh =>
      refine .cons ?_ (ih _ _ hh)
      have hu : w*b≤scale*up (w*b) scale :=
        GBLinnikPureDir7.FP.le_mul_ceilDiv (w*b) scale (by decide)
      calc
        w*a*scale = w*(a*scale) := by ac_rfl
        _ ≤ w*(b*e) := Nat.mul_le_mul_left _ hab
        _ = e*(w*b) := by ac_rfl
        _ ≤ e*(scale*up (w*b) scale) := Nat.mul_le_mul_left _ hu
        _ = up (w*b) scale*(e*scale) := by ac_rfl

private theorem rel_append {a b c d : List ℕ} {k e : ℕ}
    (h₁ : List.Forall₂ (fun a b => a*k≤b*e) a b)
    (h₂ : List.Forall₂ (fun a b => a*k≤b*e) c d) :
    List.Forall₂ (fun a b => a*k≤b*e) (a++c) (b++d) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem step_le (w a b : List ℕ) (e : ℕ)
    (h : List.Forall₂ (fun a b => a*scale≤b*e) a b) :
    List.Forall₂ (fun a b => a*scale≤b*(e*scale)) (listStep w a) (roundedStep w b) := by
  unfold listStep roundedStep
  rw [pairs_eq]
  exact step_aux_le w _ _ e (rel_append (pair_le h) (pair_le h))

private theorem base_le (B : ℕ) :
    List.Forall₂ (fun a b => a*scale≤b*(scale^(0:ℕ)))
      (List.replicate (2^(B+1)) 1) (List.replicate (2^(B+1)) scale) := by
  generalize 2^(B+1) = k
  induction k with
  | zero => exact .nil
  | succ k ih =>
    exact .cons (by simp) ih

theorem schedules_le (B : ℕ) (ws : List (List ℕ)) :
    List.Forall₂ (fun a b => a*scale≤b*scale^ws.length)
      (listSchedule B ws) (roundedSchedule B ws) := by
  induction ws with
  | nil => exact base_le B
  | cons w ws ih =>
    simpa only [listSchedule,roundedSchedule,List.length_cons,List.foldr_cons,pow_succ]
      using step_le w _ _ (scale^ws.length) ih

private theorem sum_le_of_weighted {a b : List ℕ} {d e : ℕ}
    (h : List.Forall₂ (fun a b => a*d≤b*e) a b) : a.sum*d≤b.sum*e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simpa only [List.sum_cons,Nat.add_mul] using Nat.add_le_add h ih

theorem rounded_moment {B n U : ℕ} {p q t : ℚ} {w1 w2 w3 : List ℕ}
    (h1 : cap B p q (t/3) w1 ∧ w1.length = 2^(B+1))
    (h2 : cap B p q (2*t/3) w2 ∧ w2.length = 2^(B+1))
    (h3 : cap B p q t w3 ∧ w3.length = 2^(B+1))
    (hU : (roundedSchedule B (weights n w1 w2 w3)).sum ≤ U*scale*2^(B+1)) :
    moment p q t n ≤ U := by
  have he : GBLinnikGateFree.scale=GBLinnikDir6.scale := rfl
  apply moment_certified h1 h2 h3
  rw [he]
  have hS : 0<scale := by decide
  apply Nat.le_of_mul_le_mul_right _ hS
  calc
    _ ≤ (roundedSchedule B (weights n w1 w2 w3)).sum * scale^(weights n w1 w2 w3).length :=
      sum_le_of_weighted (schedules_le B _)
    _ ≤ (U*scale*2^(B+1))*scale^(weights n w1 w2 w3).length := Nat.mul_le_mul_right _ hU
    _ = _ := by ac_rfl

end GBLinnikDir6
#print axioms GBLinnikDir6.rounded_moment
