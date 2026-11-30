import GBLinnikGatedFast

namespace GBLinnikGatedFast
open GBLinnikTransfer

def mirrorList (u : List ℕ) : List ℕ := u++u.reverse

theorem pairSums_append_even {a : List ℕ} (b : List ℕ) (he : a.length%2=0) :
    pairSums (a++b) = pairSums a ++ pairSums b := by
  match a with
  | [] => rfl
  | [u] => simp at he
  | u::v::as =>
    simp only [List.cons_append,pairSums]
    have hh : as.length%2=0 := by simp only [List.length_cons] at he; omega
    rw [pairSums_append_even b hh]

theorem pairSums_reverse_even {a : List ℕ} (he : a.length%2=0) :
    pairSums a.reverse = (pairSums a).reverse := by
  match a with
  | [] => rfl
  | [u] => simp at he
  | u::v::as =>
    have hh : as.length%2=0 := by simp only [List.length_cons] at he; omega
    have hr : as.reverse.length%2=0 := by simpa only [List.length_reverse] using hh
    rw [show (u::v::as).reverse=as.reverse++[v,u] by simp [List.reverse_cons,List.append_assoc],
      pairSums_append_even _ hr,pairSums_reverse_even hh]
    simp [pairSums,List.reverse_cons,add_comm]

theorem pairSums_mirror {u : List ℕ} (he : u.length%2=0) :
    pairSums (mirrorList u) = mirrorList (pairSums u) := by
  simp only [mirrorList,pairSums_append_even _ he,pairSums_reverse_even he]

theorem mirrorList_length (u : List ℕ) : (mirrorList u).length=2*u.length := by
  simp [mirrorList,Nat.mul_two,two_mul]

theorem mirror_rev (u : List ℕ) : (mirrorList u).reverse = mirrorList u := by
  simp [mirrorList,List.reverse_append]

theorem mirror_head (u : List ℕ) {j : ℕ} (hj : j<u.length) :
    (mirrorList u).getD j 0 = u.getD j 0 := by
  change (u++u.reverse).getD j 0 = _
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_reverse]; omega),
    List.getD_eq_getElem _ _ hj,List.getElem_append_left hj]

theorem mirror_end (u : List ℕ) {j : ℕ} (hj : j<u.length) :
    (mirrorList u).getD (2*u.length-1-j) 0 = u.getD j 0 := by
  have hi : 2*u.length-1-j<(mirrorList u).length := by rw [mirrorList_length]; omega
  rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
  have hv : (mirrorList u).length-1-(2*u.length-1-j)=j := by
    rw [mirrorList_length]
    omega
  calc
    (mirrorList u)[2*u.length-1-j] =
       (mirrorList u).reverse[(mirrorList u).length-1-(2*u.length-1-j)]'(by rw [hv,List.length_reverse,mirrorList_length]; omega) := List.getElem_eq_getElem_reverse hi
    _ = (mirrorList u)[j]'(by rw [mirrorList_length]; omega) := by simp [mirror_rev,hv]
    _ = u[j] := by exact List.getElem_append_left hj

structure Half where
  main : List ℕ
  edge : List ℕ

def Half.inflate (u : Half) : Fast := ⟨mirrorList u.main,u.edge,u.edge⟩

def Half.stage (R d K s : ℕ) (w : List ℕ) (u : Half) : Half :=
  let p := mirrorList (pairSums u.main)
  let edge := (List.range (R+1)).map (fun r => ceilDiv
    (w.getD 0 0*(u.main.getD 1 0+keep R K s r u.edge)) d)
  let mid := List.zipWith (fun a z => ceilDiv (a*z) d) w p
  ⟨mid.set 0 (edge.getD 1 0),edge⟩


theorem reverse_set_head (u : List ℕ) (y : ℕ) :
    u.reverse.set (u.length-1) y = (u.set 0 y).reverse := by
  cases u with
  | nil => rfl
  | cons a u =>
    simp only [List.reverse_cons,List.length_cons,Nat.add_sub_cancel,List.set_cons_zero]
    rw [List.set_append_right _ _ (by simp),List.length_reverse,Nat.sub_self]
    rfl

theorem mirror_set_both (u : List ℕ) (y : ℕ) (hu : 0<u.length) :
    ((mirrorList u).set 0 y).set (2*u.length-1) y = mirrorList (u.set 0 y) := by
  unfold mirrorList
  rw [List.set_append_left _ _ hu,List.set_append_right _ _ (by simp only [List.length_set]; omega),
    List.length_set,show 2*u.length-1-u.length=u.length-1 by omega,reverse_set_head]

theorem Half.stage_inflate {R d K s : ℕ} (w : List ℕ) (u : Half)
    (hL : w.length=u.main.length) (h2 : 2≤u.main.length) (hEven : u.main.length%2=0) :
    (u.stage R d K s w).inflate =
      u.inflate.stage (2*u.main.length) R d K s (mirrorList w) := by
  have hz : 0<w.length := by omega
  have hOne : 1<u.main.length := by omega
  have hZip : (mirrorList (pairSums u.main)).length=w.length := by
    rw [mirrorList_length,pairSums_length,hL]
    omega
  have hw0 := mirror_head w hz
  have hwE : (mirrorList w).getD (2*u.main.length-1) 0 = w.getD 0 0 := by
    rw [←hL]
    simpa only [Nat.sub_zero] using mirror_end w hz
  have huE : (mirrorList u.main).getD (2*u.main.length-2) 0 = u.main.getD 1 0 := by
    convert mirror_end u.main hOne using 2 <;> omega
  have hu1 := mirror_head u.main hOne
  unfold Half.inflate Half.stage Fast.stage
  dsimp only
  rw [pairSums_mirror hEven,hw0,hwE,hu1,huE]
  let p := mirrorList (pairSums u.main)
  let zip := List.zipWith (fun a z => ceilDiv (a*z) d) w p
  have hzL : zip.length=u.main.length := by
    simp only [zip,List.length_zipWith,hZip,min_self,hL,p]
  have hZ : List.zipWith (fun a z => ceilDiv (a*z) d) (mirrorList w) (p++p) = mirrorList zip := by
    change List.zipWith (fun a z => ceilDiv (a*z) d) (w++w.reverse) (p++p) = zip++zip.reverse
    rw [List.zipWith_append hZip.symm]
    have hf := List.reverse_zipWith (f:=fun a z : ℕ => ceilDiv (a*z) d) hZip.symm
    rw [mirror_rev] at hf
    rw [hf]
  rw [hZ]
  rw [←hzL,mirror_set_both _ _ (by omega)]

#print axioms Half.stage_inflate

def Half.ofList (R : ℕ) (u : List ℕ) : Half :=
  ⟨u,List.replicate (R+1) (u.getD 0 0)⟩

def Half.backward (R d K : ℕ) : ℕ → List (List ℕ) → Half → Half
  | _, [], f => f
  | s, w::ws, f => (backward R d K (s+1) ws f).stage R d K s w

theorem Half.stage_length {R d K s : ℕ} (w : List ℕ) (u : Half)
    (hL : w.length=u.main.length) (he : u.main.length%2=0) :
    (u.stage R d K s w).main.length=u.main.length := by
  have hp : (mirrorList (pairSums u.main)).length=u.main.length := by
    rw [mirrorList_length,pairSums_length]; omega
  simp only [Half.stage,List.length_set,List.length_zipWith,hL,hp,min_self]

theorem Half.backward_inflate {n R d K : ℕ} (s : ℕ) (ws : List (List ℕ)) (u : Half)
    (h2 : 2≤n) (he : n%2=0) (hu : u.main.length=n) (hw : ∀ w∈ws,w.length=n) :
    let t := Half.backward R d K s ws u
    t.main.length=n ∧ t.inflate = Fast.backward (2*n) R d K s (ws.map mirrorList) u.inflate := by
  induction ws generalizing s with
  | nil => exact ⟨hu,rfl⟩
  | cons w ws ih =>
    have ⟨hl,h⟩ := ih (s+1) (fun x hx => hw x (by simp [hx]))
    have hw' : w.length=n := hw _ (by simp)
    simp only [Half.backward,List.map_cons,Fast.backward]
    exact ⟨(Half.stage_length _ _ (hw'.trans hl.symm) (hl ▸ he)).trans hl, by
      have hh := Half.stage_inflate (R:=R) (d:=d) (K:=K) (s:=s) w
         (Half.backward R d K (s+1) ws u) (hw'.trans hl.symm) (hl ▸ h2) (hl ▸ he)
      rwa [hl,h] at hh⟩

theorem Half.ofList_inflate (R : ℕ) (u : List ℕ) (hu : 0<u.length) :
    (Half.ofList R u).inflate = Fast.ofList R (mirrorList u) := by
  have hh := mirror_head u hu
  have he : (mirrorList u).getD ((mirrorList u).length-1) 0 = u.getD 0 0 := by
    rw [mirrorList_length]
    simpa only [Nat.sub_zero] using mirror_end u hu
  simp only [Half.inflate,Half.ofList,Fast.ofList,hh,he]

#print axioms Half.backward_inflate
end GBLinnikGatedFast
