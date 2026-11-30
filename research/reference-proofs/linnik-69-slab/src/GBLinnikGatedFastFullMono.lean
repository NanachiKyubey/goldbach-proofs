import GBLinnikGatedFastMono
import GBLinnikGatedFastWindows

namespace GBLinnikGatedFast
open GBLinnikTransfer

def Fast.dom (u v : Fast) : Prop :=
  ListLE u.main v.main ∧ ListLE u.left v.left ∧ ListLE u.right v.right

def Fast.checked (u v : Fast) : Bool :=
  listCheck u.main v.main && (listCheck u.left v.left && listCheck u.right v.right)

theorem Fast.dom_of_check {u v : Fast} (h : u.checked v = true) : u.dom v := by
  simp only [Fast.checked,Bool.and_eq_true] at h
  exact ⟨listLE_of_check h.1,listLE_of_check h.2.1,listLE_of_check h.2.2⟩

theorem Fast.dom_trans {u v z : Fast} (hu : u.dom v) (hv : v.dom z) : u.dom z :=
  ⟨listLE_trans hu.1 hv.1,listLE_trans hu.2.1 hv.2.1,listLE_trans hu.2.2 hv.2.2⟩

theorem Fast.stage_mono {N R d K s : ℕ} (w : List ℕ) {u v : Fast} (h : u.dom v) :
    (u.stage N R d K s w).dom (v.stage N R d K s w) := by
  let edge (z : Fast) (i j : ℕ) (l : List ℕ) := (List.range (R+1)).map (fun r => ceilDiv
    (w.getD i 0*(z.main.getD j 0+keep R K s r l)) d)
  have he (i j : ℕ) {x y : List ℕ} (hxy : ListLE x y) :
      ListLE (edge u i j x) (edge v i j y) := by
    apply range_mono
    intro r
    exact ceil_mono _ (Nat.mul_le_mul_left _ (Nat.add_le_add (read_mono h.1 j) (keep_mono R K s r hxy)))
  have hl := he 0 1 h.2.1
  have hr := he (N-1) (N-2) h.2.2
  have hp := pair_mono h.1
  refine ⟨?_,hl,hr⟩
  exact set_mono (set_mono (zip_mono d w (List.rel_append hp hp)) (read_mono hl 1) 0) (read_mono hr 1) (N-1)

theorem Fast.backward_mono {N R d K s : ℕ} (ws : List (List ℕ)) {u v : Fast} (h : u.dom v) :
    (Fast.backward N R d K s ws u).dom (Fast.backward N R d K s ws v) := by
  induction ws generalizing s with
  | nil => exact h
  | cons w ws ih => exact Fast.stage_mono w (ih (s:=s+1))

#print axioms Fast.backward_mono
end GBLinnikGatedFast
