import GBLinnikTransferRunCache
import GBLinnikTransferIntegral
import Mathlib.Data.List.GetD
namespace GBLinnikGatedFast
open GBLinnikTransfer
def pairSums : List ℕ → List ℕ
  | a :: b :: xs => (a+b) :: pairSums xs
  | _ => []
def listStep (w u : List ℕ) : List ℕ :=
  let p := pairSums u
  List.zipWith (fun a b => a*b) w (p++p)

theorem pairSums_length (xs : List ℕ) : (pairSums xs).length = xs.length/2 := by
  match xs with
  | [] => rfl
  | [_] => simp [pairSums]
  | a::b::xs =>
    simp only [pairSums,List.length_cons,pairSums_length xs]
    omega

theorem pairSums_get (xs : List ℕ) (k : ℕ) (hk : k < (pairSums xs).length)
    (h0 : 2*k < xs.length := by rw [pairSums_length] at hk; omega)
    (h1 : 2*k+1 < xs.length := by rw [pairSums_length] at hk; omega) :
    (pairSums xs)[k] = xs[2*k]+xs[2*k+1] := by
  match xs with
  | [] => contradiction
  | [_] => contradiction
  | a::b::xs =>
    cases k with
    | zero => rfl
    | succ k =>
      have hs : k < (pairSums xs).length := by simpa [pairSums] using hk
      have e0 : 2*(k+1) = 2*k+1+1 := by omega
      have e1 : 2*(k+1)+1 = (2*k+1)+1+1 := by omega
      simp only [pairSums,List.getElem_cons_succ,e0]
      exact pairSums_get xs k hs (by rw [pairSums_length] at hs; omega) (by rw [pairSums_length] at hs; omega)

theorem listStep_length {B : ℕ} (w u : List ℕ) (hw : w.length = 2^(B+1)) (hu : u.length = 2^(B+1)) :
    (listStep w u).length = 2^(B+1) := by
  simp [listStep,List.length_zipWith,pairSums_length,hw,hu,pow_succ]
  omega

def readPow {B : ℕ} (xs : List ℕ) (j : Fin (2^(B+1))) : ℕ := xs.getD j.val 0

theorem readPow_get {B : ℕ} (xs : List ℕ) (j : Fin (2^(B+1))) (hx : j.val < xs.length) :
    readPow xs j = xs[j.val] := by
  simp [readPow,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]

theorem repeatPairs_get {B : ℕ} (u : List ℕ) (hu : u.length=2^(B+1)) (j : Fin (2^(B+1)))
    (hj : j.val < (pairSums u ++ pairSums u).length) :
    (pairSums u ++ pairSums u)[j.val] =
      readPow u (nextB (B+1) false j) + readPow u (nextB (B+1) true j) := by
  have he : (2:ℕ)^(B+1) = 2*(2:ℕ)^B := by rw [pow_succ, mul_comm]
  have hp : (pairSums u).length = 2^B := by simp [pairSums_length,hu,he]
  have hj' : j.val < 2^(B+1) := j.isLt
  rw [readPow_get _ _ (by rw [hu]; exact (nextB (B+1) false j).isLt),
    readPow_get _ _ (by rw [hu]; exact (nextB (B+1) true j).isLt)]
  simp only [nextB,next,Bool.false_eq_true,ite_false,add_zero,ite_true,Fin.val_mk]
  change _ = u[(2*j.val)%2^(B+1)]+u[(2*j.val+1)%2^(B+1)]
  by_cases h : j.val < 2^B
  · rw [List.getElem_append_left (by omega),pairSums_get u j.val (by omega) (by omega) (by omega)]
    have h0 := Nat.mod_eq_of_lt (by omega : 2*j.val < 2^(B+1))
    have h1 := Nat.mod_eq_of_lt (by omega : 2*j.val+1 < 2^(B+1))
    congr 1 <;> congr 1 <;> omega
  · rw [List.getElem_append_right (by omega),pairSums_get u (j.val-(pairSums u).length) (by omega) (by omega) (by omega)]
    have h0 : (2*j.val)%2^(B+1) = 2*j.val-2^(B+1) := by
      rw [Nat.mod_eq_sub_mod (by omega : 2^(B+1) ≤ 2*j.val), Nat.mod_eq_of_lt (by omega)]
    have h1 : (2*j.val+1)%2^(B+1) = 2*j.val+1-2^(B+1) := by
      rw [Nat.mod_eq_sub_mod (by omega : 2^(B+1) ≤ 2*j.val+1), Nat.mod_eq_of_lt (by omega)]
    congr 1 <;> congr 1 <;> omega


structure Fast where
  main : List ℕ
  left : List ℕ
  right : List ℕ

def Fast.ofList (R : ℕ) (u : List ℕ) : Fast :=
  ⟨u,List.replicate (R+1) (u.getD 0 0),List.replicate (R+1) (u.getD (u.length-1) 0)⟩

def Fast.lookup (N : ℕ) (f : Fast) (v : RunState) : ℕ :=
  if v.1=0 then f.left.getD v.2 0
  else if v.1=N-1 then f.right.getD v.2 0 else f.main.getD v.1 0

def keep (R K s r : ℕ) (u : List ℕ) : ℕ :=
  if r+1=R ∧ s+2-R≤K then 0 else u.getD (min R (r+1)) 0

def Fast.stage (N R d K s : ℕ) (w : List ℕ) (f : Fast) : Fast :=
  let p := pairSums f.main
  let leftEdge := f.main.getD 1 0
  let rightEdge := f.main.getD (N-2) 0
  let leftW := w.getD 0 0
  let rightW := w.getD (N-1) 0
  let left := (List.range (R+1)).map (fun r => ceilDiv (leftW*(leftEdge+keep R K s r f.left)) d)
  let right := (List.range (R+1)).map (fun r => ceilDiv (rightW*(rightEdge+keep R K s r f.right)) d)
  let mid := List.zipWith (fun a z => ceilDiv (a*z) d) w (p++p)
  ⟨(mid.set 0 (left.getD 1 0)).set (N-1) (right.getD 1 0),left,right⟩

def Fast.backward (N R d K : ℕ) : ℕ → List (List ℕ) → Fast → Fast
  | _, [], f => f
  | s, w::ws, f => (backward N R d K (s+1) ws f).stage N R d K s w

theorem exact_next_interior {B M K s : ℕ} {j : ℕ} {b : Bool}
    (h0 : j≠0) (h1 : j≠2^B-1) :
    runStep B M K s (j,0) b = some (runInit B (next B j b)) := by
  unfold runStep runInit
  dsimp only
  split
  · rename_i he
    have hn : next B j b ≠ j := fun hh => he.elim (fun h => h0 (hh.symm.trans h)) (fun h => h1 (hh.symm.trans h))
    rw [if_neg hn]
  · rfl

theorem exact_next_left {B M K s r : ℕ} :
    let N := 2^(B+1)
    let R := M-(B+1)+1
    runStep (B+1) M K s (0,r) false =
      (if r+1=R ∧ s+2-R≤K then none else some (0,min R (r+1))) ∧
    runStep (B+1) M K s (0,r) true = some (runInit (B+1) 1) := by
  dsimp
  have hN : 1 < (2:ℕ)^(B+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^B := by positivity
    omega
  have h0 : next (B+1) 0 false = 0 := by simp [next]
  have h1 : next (B+1) 0 true = 1 := by simpa [next] using (Nat.mod_eq_of_lt hN)
  constructor
  · simp [runStep,h0,isExtreme]
  · by_cases h : isExtreme (B+1) 1 <;> simp [runStep,h1,runInit,h]

theorem exact_next_right {B M K s r : ℕ} :
    let N := 2^(B+1)
    let R := M-(B+1)+1
    runStep (B+1) M K s (N-1,r) false = some (runInit (B+1) (N-2)) ∧
    runStep (B+1) M K s (N-1,r) true =
      (if r+1=R ∧ s+2-R≤K then none else some (N-1,min R (r+1))) := by
  dsimp
  let N := 2^(B+1)
  have hN : 1<N := by
    unfold N
    rw [pow_succ]
    have h : 0 < (2:ℕ)^B := by positivity
    omega
  have h0 : next (B+1) (N-1) false = N-2 := by
    have hq : N≤2*(N-1) := by omega
    unfold next
    simp only [Bool.false_eq_true,ite_false,add_zero]
    rw [Nat.mod_eq_sub_mod hq,Nat.mod_eq_of_lt (by omega : 2*(N-1)-N<N)]
    omega
  have h1 : next (B+1) (N-1) true = N-1 := by
    unfold next
    simp only [ite_true]
    rw [Nat.mod_eq_sub_mod (by omega : N≤2*(N-1)+1),Nat.mod_eq_of_lt (by omega : 2*(N-1)+1-N<N)]
    omega
  change runStep (B+1) M K s (N-1,r) false = _ ∧ runStep (B+1) M K s (N-1,r) true = _
  constructor
  · by_cases h : isExtreme (B+1) (N-2) <;> simp [runStep,h0,runInit,show N-2≠N-1 by omega,h,N]
  · have he : isExtreme (B+1) (N-1) := Or.inr rfl
    simp [runStep,h1,he,N]


def Fast.valid (B R : ℕ) (f : Fast) (F : RunState→ℕ) : Prop :=
  f.main.length = 2^B ∧
  (∀ j<2^B, f.main.getD j 0 = F (runInit B j)) ∧
  (∀ r≤R, f.left.getD r 0 = F (0,r)) ∧
  (∀ r≤R, f.right.getD r 0 = F (2^B-1,r))

theorem range_map_getD (n : ℕ) (g : ℕ→ℕ) (j : ℕ) (hj : j<n) :
    ((List.range n).map g).getD j 0 = g j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getElem_range]

theorem Fast.ofList_valid {B R : ℕ} (u : List ℕ) (hu : u.length=2^B) :
    (ofList R u).valid B R (fun v => u.getD v.1 0) := by
  refine ⟨hu,fun _ _ => rfl, ?_, ?_⟩
  · intro r hr
    rw [Fast.ofList,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_replicate]
  · intro r hr
    rw [Fast.ofList,List.getD_eq_getElem _ _ (by simp; omega),List.getElem_replicate,hu]

theorem Fast.stage_valid {B M d K s : ℕ} {u : Fast} {F : RunState→ℕ}
    (hf : u.valid (B+1) (M-(B+1)+1) F)
    (w : List ℕ) (hw : w.length=2^(B+1)) :
    (u.stage (2^(B+1)) (M-(B+1)+1) d K s w).valid (B+1) (M-(B+1)+1)
      (fun v => ceilDiv (w.getD v.1 0 *
        (orZero F (runStep (B+1) M K s v false)+orZero F (runStep (B+1) M K s v true))) d) := by
  let N := (2:ℕ)^(B+1)
  let R := M-(B+1)+1
  let T := u.stage N R d K s w
  let F' := fun v : RunState => ceilDiv (w.getD v.1 0 *
         (orZero F (runStep (B+1) M K s v false)+orZero F (runStep (B+1) M K s v true))) d
  obtain ⟨hmain,hfmain,hleft,hright⟩ := hf
  change u.main.length=N at hmain
  change w.length=N at hw
  have hN : 1<N := by
    unfold N
    rw [pow_succ]
    have h : 0 < (2:ℕ)^B := by positivity
    omega
  have hR : 0<R := by unfold R; omega
  have hp : (pairSums u.main ++ pairSums u.main).length = N := by
    simp only [List.length_append,pairSums_length,hmain]
    have he : N = 2*(2:ℕ)^B := by unfold N; rw [pow_succ,mul_comm]
    omega
  let mid := List.zipWith (fun a z => ceilDiv (a*z) d) w (pairSums u.main++pairSums u.main)
  have hm : mid.length=N := by simp only [mid,List.length_zipWith,hw,hp,min_self]
  have hT : T.main = (mid.set 0 (T.left.getD 1 0)).set (N-1) (T.right.getD 1 0) := rfl
  have hTm : T.main.length=N := by simp [hT,hm]
  have hL (r : ℕ) (hr : r≤R) : T.left.getD r 0 = F' (0,r) := by
    change ((List.range (R+1)).map (fun r => ceilDiv
      (w.getD 0 0*(u.main.getD 1 0+keep R K s r u.left)) d)).getD r 0 = _
    rw [range_map_getD _ _ _ (by omega)]
    unfold F'
    dsimp only
    rw [(exact_next_left (B:=B) (M:=M) (K:=K) (s:=s) (r:=r)).1,
      (exact_next_left (B:=B) (M:=M) (K:=K) (s:=s) (r:=r)).2,
      hfmain 1 hN]
    by_cases hg : r+1=R ∧ s+2-R≤K
    · have hg' : r+1=M-(B+1)+1 ∧ s+2-(M-(B+1)+1)≤K := hg
      simp only [keep,ite_eq_left hg,ite_eq_left hg',orZero,Option.elim,zero_add,add_zero]
    · have hmin := hleft (min R (r+1)) (min_le_left _ _)
      have hg' : ¬ (r+1=M-(B+1)+1 ∧ s+2-(M-(B+1)+1)≤K) := hg
      simp only [keep,ite_eq_right hg,ite_eq_right hg',orZero,Option.elim,hmin,add_comm]
      simp only [R, show 1+(M-(B+1)) = M-(B+1)+1 by omega, ite_eq_right hg']
  have hRo (r : ℕ) (hr : r≤R) : T.right.getD r 0 = F' (N-1,r) := by
    change ((List.range (R+1)).map (fun r => ceilDiv
      (w.getD (N-1) 0*(u.main.getD (N-2) 0+keep R K s r u.right)) d)).getD r 0 = _
    rw [range_map_getD _ _ _ (by omega)]
    unfold F'
    dsimp only
    rw [(exact_next_right (B:=B) (M:=M) (K:=K) (s:=s) (r:=r)).1,
      (exact_next_right (B:=B) (M:=M) (K:=K) (s:=s) (r:=r)).2,
      hfmain (N-2) (by omega)]
    by_cases hg : r+1=R ∧ s+2-R≤K
    · have hg' : r+1=M-(B+1)+1 ∧ s+2-(M-(B+1)+1)≤K := hg
      simp only [keep,ite_eq_left hg,ite_eq_left hg',orZero,Option.elim,add_zero,N]
    · have hmin := hright (min R (r+1)) (min_le_left _ _)
      have hg' : ¬ (r+1=M-(B+1)+1 ∧ s+2-(M-(B+1)+1)≤K) := hg
      simp only [keep,ite_eq_right hg,ite_eq_right hg',orZero,Option.elim,hmin,N]
      rfl
  refine ⟨hTm,?_,hL,hRo⟩
  intro j hj
  change j<N at hj
  rw [hT]
  rw [List.getD_eq_getElem _ _ (by simpa [hm] using hj),
    List.getElem_set,List.getElem_set]
  by_cases h0 : j=0
  · subst j
    rw [if_neg (by omega : N-1≠0),if_pos rfl,hL 1 (by omega)]
    rw [show runInit (B+1) 0 = (0,1) by simp [runInit,isExtreme]]
  by_cases h1 : j=N-1
  · subst j
    rw [if_pos rfl,hRo 1 (by omega)]
    rw [show runInit (B+1) (N-1) = (N-1,1) by simp [runInit,isExtreme,N]]
  rw [if_neg (Ne.symm h1),if_neg (Ne.symm h0)]
  have he : ¬isExtreme (B+1) j := fun h => h.elim h0 h1
  change mid[j]'(hm.symm ▸ hj) = F' (runInit (B+1) j)
  rw [show runInit (B+1) j = (j,0) by simp [runInit,he]]
  unfold F' mid
  rw [List.getElem_zipWith,repeatPairs_get u.main hmain ⟨j,hj⟩ (by simpa only [hp] using hj),
    List.getD_eq_getElem w 0 (hw.symm ▸ hj)]
  simp only [readPow,nextB]
  have hh (b : Bool) : u.main.getD (next (B+1) j b) 0 =
      orZero F (runStep (B+1) M K s (j,0) b) := by
    rw [exact_next_interior h0 h1]
    exact hfmain _ (Nat.mod_lt _ (by positivity))
  rw [hh false,hh true]


theorem Fast.backward_valid {B M d K : ℕ} (s : ℕ) (ws : List (List ℕ)) (u : List ℕ)
    (hu : u.length=2^(B+1)) (hw : ∀ w∈ws, w.length=2^(B+1)) :
    (Fast.backward (2^(B+1)) (M-(B+1)+1) d K s ws (Fast.ofList (M-(B+1)+1) u)).valid
      (B+1) (M-(B+1)+1)
      (guardedScheduleNat d (runRows (B+1) M K s
        (ws.map (fun w v => w.getD v.1 0))) (fun v => u.getD v.1 0)) := by
  induction ws generalizing s with
  | nil => exact Fast.ofList_valid u hu
  | cons w ws ih =>
    simp only [Fast.backward,List.map_cons,runRows,guardedScheduleNat]
    exact Fast.stage_valid (ih (s+1) (fun v hv => hw v (by simp [hv]))) w (hw w (by simp))

#print axioms Fast.backward_valid
end GBLinnikGatedFast
