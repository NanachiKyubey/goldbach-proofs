import GBLinnikGatedFastHalf
import Mathlib.Data.List.Forall2

namespace GBLinnikGatedFast
open GBLinnikTransfer

def ListLE (xs ys : List ℕ) : Prop := List.Forall₂ (·≤·) xs ys

theorem read_mono {xs ys : List ℕ} (h : ListLE xs ys) (j : ℕ) : xs.getD j 0≤ys.getD j 0 := by
  by_cases hj : j<xs.length
  · have hJ : j<ys.length := by rwa [←h.length_eq]
    rw [List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hJ]
    exact h.get hj hJ
  · have hJ : ¬j<ys.length := by rwa [←h.length_eq]
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,getElem?_neg xs j hj,getElem?_neg ys j hJ]

theorem pair_mono {xs ys : List ℕ} (h : ListLE xs ys) : ListLE (pairSums xs) (pairSums ys) := by
  unfold ListLE at h
  match h with
  | .nil => exact .nil
  | .cons h₀ .nil => exact .nil
  | .cons h₀ (.cons h₁ hₜ) => exact .cons (Nat.add_le_add h₀ h₁) (pair_mono hₜ)

theorem set_mono {xs ys : List ℕ} {a b : ℕ} (h : ListLE xs ys) (hab : a≤b) (j : ℕ) :
    ListLE (xs.set j a) (ys.set j b) := by
  unfold ListLE at h
  induction h generalizing j with
  | nil => exact .nil
  | cons h0 ht ih =>
    cases j with
    | zero => exact .cons hab ht
    | succ j => exact .cons h0 (ih j)

theorem ceil_mono (d : ℕ) {a b : ℕ} (hab : a≤b) : ceilDiv a d≤ceilDiv b d :=
  Nat.div_le_div_right (Nat.add_le_add_right hab _)

theorem zip_mono (d : ℕ) (w : List ℕ) {xs ys : List ℕ} (h : ListLE xs ys) :
    ListLE (List.zipWith (fun a x => ceilDiv (a*x) d) w xs)
           (List.zipWith (fun a x => ceilDiv (a*x) d) w ys) := by
  unfold ListLE at h
  induction h generalizing w with
  | nil => cases w <;> exact .nil
  | cons h0 ht ih =>
    cases w with
    | nil => exact .nil
    | cons a w => exact .cons (ceil_mono d (Nat.mul_le_mul_left a h0)) (ih w)

theorem range_mono {n : ℕ} {g h : ℕ→ℕ} (hg : ∀ j, g j≤h j) :
    ListLE ((List.range n).map g) ((List.range n).map h) := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i hi hi'
  simpa only [List.get_eq_getElem,List.getElem_map,List.getElem_range] using hg i

theorem mirror_mono {xs ys : List ℕ} (h : ListLE xs ys) : ListLE (mirrorList xs) (mirrorList ys) :=
  List.rel_append h (List.rel_reverse h)

theorem keep_mono (R K s r : ℕ) {xs ys : List ℕ} (h : ListLE xs ys) :
    keep R K s r xs ≤ keep R K s r ys := by
  unfold keep
  split
  · exact le_rfl
  · exact read_mono h _

def Half.dom (u v : Half) : Prop := ListLE u.main v.main ∧ ListLE u.edge v.edge

theorem listLE_trans {xs ys zs : List ℕ} (h : ListLE xs ys) (k : ListLE ys zs) : ListLE xs zs := by
  apply List.forall₂_of_length_eq_of_get (h.length_eq.trans k.length_eq)
  intro i hi hj
  have hv : i<ys.length := by rw [←h.length_eq]; exact hi
  exact (h.get hi hv).trans (k.get hv hj)

theorem Half.dom_trans {u v z : Half} (hu : u.dom v) (hv : v.dom z) : u.dom z :=
  ⟨listLE_trans hu.1 hv.1,listLE_trans hu.2 hv.2⟩

theorem Half.stage_mono {R d K s : ℕ} (w : List ℕ) {u v : Half} (h : u.dom v) :
    (u.stage R d K s w).dom (v.stage R d K s w) := by
  let el (z : Half) := (List.range (R+1)).map (fun r => ceilDiv
    (w.getD 0 0*(z.main.getD 1 0+keep R K s r z.edge)) d)
  have hb : ListLE (el u) (el v) := by
    apply range_mono
    intro r
    exact ceil_mono _ (Nat.mul_le_mul_left _ (Nat.add_le_add (read_mono h.1 1) (keep_mono R K s r h.2)))
  exact ⟨set_mono (zip_mono d w (mirror_mono (pair_mono h.1))) (read_mono hb 1) 0,hb⟩

theorem Half.backward_mono {R d K s : ℕ} (ws : List (List ℕ)) {u v : Half} (h : u.dom v) :
    (Half.backward R d K s ws u).dom (Half.backward R d K s ws v) := by
  induction ws generalizing s with
  | nil => exact h
  | cons w ws ih => exact Half.stage_mono w (ih (s:=s+1))

theorem Half.backward_append (R d K s : ℕ) (xs ys : List (List ℕ)) (f : Half) :
    Half.backward R d K s (xs++ys) f =
      Half.backward R d K s xs (Half.backward R d K (s+xs.length) ys f) := by
  induction xs generalizing s with
  | nil => simp [Half.backward]
  | cons x xs ih =>
    simp only [List.cons_append,Half.backward,List.length_cons]
    rw [ih,show s+1+xs.length = s+(xs.length+1) by omega]

theorem sum_mono {xs ys : List ℕ} (h : ListLE xs ys) : xs.sum≤ys.sum := by
  unfold ListLE at h
  induction h with
  | nil => exact le_rfl
  | cons h0 _ ih => exact Nat.add_le_add h0 ih

#print axioms Half.backward_mono
#print axioms Half.backward_append

def listCheck : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::as,b::bs => decide (a≤b) && listCheck as bs
  | _,_ => false

theorem listLE_of_check {xs ys : List ℕ} (h : listCheck xs ys = true) : ListLE xs ys := by
  match xs,ys with
  | [],[] => exact .nil
  | a::as,[] => contradiction
  | [],b::bs => contradiction
  | a::as,b::bs =>
    simp only [listCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .cons h.1 (listLE_of_check h.2)

def Half.checked (u v : Half) : Bool := listCheck u.main v.main && listCheck u.edge v.edge

theorem Half.dom_of_check {u v : Half} (h : u.checked v = true) : u.dom v := by
  simp only [Half.checked,Bool.and_eq_true] at h
  exact ⟨listLE_of_check h.1,listLE_of_check h.2⟩

end GBLinnikGatedFast
