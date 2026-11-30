import GBLinnikGatedForwardMass
import GBLinnikGatedFast

namespace GBLinnikGatedForward
open GBLinnikTransfer GBLinnikGatedFast Finset

def dupPair : List ℕ → List ℕ
  | [] => []
  | a::xs => a::a::dupPair xs

theorem dupPair_length (xs : List ℕ) : (dupPair xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [dupPair,List.length_cons,ih]; omega

theorem dupPair_get (xs : List ℕ) (j : ℕ) :
    (dupPair xs).getD j 0=xs.getD (j/2) 0 := by
  induction xs generalizing j with
  | nil => simp [dupPair]
  | cons a xs ih =>
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    simp only [dupPair,List.getD_cons_succ]
    rw [ih,show (j+1+1)/2=j/2+1 by omega]
    rfl

def forwardPairs (u : List ℕ) (H : ℕ) : List ℕ :=
  dupPair (List.zipWith (·+·) (u.take H) (u.drop H))

theorem forwardPairs_length {u : List ℕ} {H : ℕ} (h : u.length=2*H) :
    (forwardPairs u H).length=2*H := by
  unfold forwardPairs
  rw [dupPair_length,List.length_zipWith,List.length_take,List.length_drop,h]
  omega

theorem forwardPairs_get {u : List ℕ} {H j : ℕ} (h : u.length=2*H) (hj : j<2*H) :
    (forwardPairs u H).getD j 0=u.getD (j/2) 0+u.getD (j/2+H) 0 := by
  unfold forwardPairs
  rw [dupPair_get]
  have h0 : j/2 < u.length := by omega
  have h1 : j/2+H < u.length := by omega
  have hh : j/2 < (List.zipWith (·+·) (u.take H) (u.drop H)).length := by
    rw [List.length_zipWith,List.length_take,List.length_drop,h]
    omega
  rw [List.getD_eq_getElem _ _ hh,List.getElem_zipWith,List.getElem_take,List.getElem_drop,
    List.getD_eq_getElem _ _ h0,List.getD_eq_getElem _ _ h1]
  congr 1
  congr 1
  omega

def Fast.shaped (N R : ℕ) (u : Fast) : Prop :=
  u.main.length=N ∧ u.left.length=R+1 ∧ u.right.length=R+1

def edgeSpend (i d : ℕ) (w r : List ℕ) (R : ℕ) : ℕ :=
  ∑ j∈range (R+1), ceilDiv (w.getD i 0*r.getD j 0) d

def parentTable (N R d : ℕ) (w : List ℕ) (u : Fast) : List ℕ :=
  ((List.zipWith (fun a p => ceilDiv (a*p) d) w u.main).set 0
    (edgeSpend 0 d w u.left R)).set (N-1) (edgeSpend (N-1) d w u.right R)

def staySpend (i d R K s k : ℕ) (w e : List ℕ) : ℕ :=
  ∑ j∈range (R+1), if ¬(j+1=R ∧ s+2-R≤K) ∧ k=min R (j+1)
    then ceilDiv (w.getD i 0*e.getD j 0) d else 0

def forwardStage (H R d K s : ℕ) (w : List ℕ) (u : Fast) : Fast :=
  let P := parentTable (2*H) R d w u
  let l := (List.range (R+1)).map (fun j => staySpend 0 d R K s j w u.left +
    (if j=1 then P.getD H 0 else 0))
  let r := (List.range (R+1)).map (fun j => staySpend (2*H-1) d R K s j w u.right +
    (if j=1 then P.getD (H-1) 0 else 0))
  ⟨forwardPairs P H,l,r⟩

private theorem readSet {xs : List ℕ} {j i v : ℕ} (hj : j<xs.length) :
    (xs.set i v).getD j 0=if i=j then v else xs.getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_set] using hj),
    List.getElem_set,List.getD_eq_getElem _ _ hj]

theorem parentTable_len {N R d : ℕ} {u : Fast} (hu : Fast.shaped N R u)
    {w : List ℕ} (hw : w.length=N) :
    (parentTable N R d w u).length=N := by
  simp only [parentTable,List.length_set,List.length_zipWith,hw,hu.1,min_self]

theorem parentTable_get {B R d j : ℕ} {u : Fast} (hu : Fast.shaped (2^(B+1)) R u)
    {w : List ℕ} (hw : w.length=2^(B+1)) (hj : j<2^(B+1)) :
    (parentTable (2^(B+1)) R d w u).getD j 0 =
      parentMass (B+1) R d (fun v => w.getD v.1 0) (u.lookup (2^(B+1))) j := by
  let N := (2:ℕ)^(B+1)
  have hN : 1<N := by
    unfold N
    rw [pow_succ]
    have hp : 0<(2:ℕ)^B := by positivity
    omega
  let z := List.zipWith (fun a p => ceilDiv (a*p) d) w u.main
  have hz : z.length=N := by simp only [z,List.length_zipWith,hw,hu.1,min_self,N]
  change ((z.set 0 (edgeSpend 0 d w u.left R)).set (N-1) (edgeSpend (N-1) d w u.right R)).getD j 0 = _
  rw [readSet (by simpa only [List.length_set,hz] using hj),readSet (by simpa only [hz] using hj)]
  by_cases h0 : j=0
  · subst j
    rw [ite_eq_right (by omega : N-1≠0),if_pos rfl,parentMass_extreme (by omega : 0<N) (Or.inl rfl)]
    simp only [Fast.lookup,Prod.fst,Prod.snd,ite_true,edgeSpend]
  · by_cases h1 : j=N-1
    · subst j
      rw [if_pos rfl,parentMass_extreme (by omega : N-1<N) (Or.inr rfl)]
      simp only [Fast.lookup,Prod.fst,Prod.snd,ite_eq_right (by omega : N-1≠0),show N-1=2^(B+1)-1 from rfl,ite_true,show 2^(B+1)-1≠0 from h0,ite_false,edgeSpend]
    · rw [ite_eq_right (Ne.symm h1),ite_eq_right (Ne.symm h0),
        parentMass_regular hj (fun h => h.elim h0 h1)]
      rw [List.getD_eq_getElem _ _ (by simpa only [hz] using hj)]
      unfold z
      rw [List.getElem_zipWith,←List.getD_eq_getElem _ 0 (hw.symm ▸ hj),
        ←List.getD_eq_getElem _ 0 (hu.1.symm ▸ hj)]
      simp only [Fast.lookup,Prod.fst,Prod.snd,h0,h1,show j≠2^(B+1)-1 from h1,ite_false]

theorem forwardStage_shape {H R d K s : ℕ} {w : List ℕ} {u : Fast}
    (hw : w.length=2*H) (hu : Fast.shaped (2*H) R u) :
    Fast.shaped (2*H) R (forwardStage H R d K s w u) := by
  refine ⟨forwardPairs_length (parentTable_len hu hw),?_,?_⟩
  · simp only [forwardStage,List.length_map,List.length_range]
  · simp only [forwardStage,List.length_map,List.length_range]

#print axioms parentTable_get

theorem forwardStage_get {B M K d s : ℕ} {w : List ℕ} {u : Fast}
    (hw : w.length=2^(B+1)) (hu : Fast.shaped (2^(B+1)) (M-(B+1)+1) u)
    {v : RunState} (hv : tableValid (B+1) (M-(B+1)+1) v) :
    (forwardStage (2^B) (M-(B+1)+1) d K s w u).lookup (2^(B+1)) v =
      pushNat d (runSet (B+1) (M-(B+1)+1)) (stepGuard (B+1) M K s)
        (fun j => w.getD j.1 0) (u.lookup (2^(B+1))) v := by
  let H := 2^B
  let N := (2:ℕ)^(B+1)
  let R := M-(B+1)+1
  let P := parentTable N R d w u
  let T := forwardStage H R d K s w u
  have hNH : N=2*H := by unfold N H; rw [pow_succ,mul_comm]
  have hH : 0<H := by unfold H; positivity
  have hN : 1<N := by omega
  have hPL : P.length=N := parentTable_len hu hw
  have hr (j : ℕ) (hj : j < N) : P.getD j 0 =
      parentMass (B+1) R d (fun j => w.getD j.1 0) (u.lookup N) j :=
    parentTable_get hu hw hj
  rcases v with ⟨j,k⟩
  have hj : j<N := hv.1
  have hk : k≤R := hv.2.1
  have hleft : T.left =
    (List.range (R+1)).map (fun k => staySpend 0 d R K s k w u.left +
      (if k=1 then P.getD H 0 else 0)) := by unfold T forwardStage P; rw [hNH]
  have hright : T.right =
    (List.range (R+1)).map (fun k => staySpend (N-1) d R K s k w u.right +
      (if k=1 then P.getD (H-1) 0 else 0)) := by unfold T forwardStage P; rw [hNH]
  have hmain : T.main=forwardPairs P H := by unfold T forwardStage P; rw [hNH]
  change T.lookup N (j,k) = _
  by_cases h0 : j=0
  · subst j
    rw [Fast.lookup]
    simp only [ite_true,Prod.fst,Prod.snd]
    rw [hleft,range_map_getD _ _ _ (by omega),push_left_edge,hr H (by omega)]
    simp only [staySpend,edgeMass,Fast.lookup,Prod.fst,Prod.snd,ite_true,H,N,R]
  · by_cases h1 : j=N-1
    · subst j
      rw [Fast.lookup]
      simp only [Prod.fst,Prod.snd,ite_eq_right (by omega : N-1≠0),ite_true]
      rw [hright,range_map_getD _ _ _ (by omega),push_right_edge,hr (H-1) (by omega)]
      simp only [staySpend,edgeMass,Fast.lookup,Prod.fst,Prod.snd,
        ite_eq_right (by omega : N-1≠0),ite_true,H,N,R]
    · have hn : ¬isExtreme (B+1) j := fun h => h.elim h0 h1
      have hK0 : k=0 := hv.2.2 hn
      subst k
      simp only [Fast.lookup,Prod.fst,Prod.snd,h0,h1,ite_false]
      rw [hmain,forwardPairs_get (hPL.trans hNH) (hNH ▸ hj),push_regular hj hn,
        hr (j/2) (by omega),hr (j/2+H) (by omega)]

def forwardFast (H R d K : ℕ) : ℕ → List (List ℕ) → Fast → Fast
  | _, [], u => u
  | s, w::ws, u => forwardFast H R d K (s+1) ws (forwardStage H R d K s w u)

theorem forwardFast_get {B M K d : ℕ} (s : ℕ) (ws : List (List ℕ)) (u : Fast)
    (hw : ∀ w∈ws,w.length=2^(B+1))
    (hu : Fast.shaped (2^(B+1)) (M-(B+1)+1) u)
    (F : RunState→ℕ) (hF : ∀ j, tableValid (B+1) (M-(B+1)+1) j →
      u.lookup (2^(B+1)) j=F j)
    {v : RunState} (hv : tableValid (B+1) (M-(B+1)+1) v) :
    (forwardFast (2^B) (M-(B+1)+1) d K s ws u).lookup (2^(B+1)) v =
    forwardNat d (runSet (B+1) (M-(B+1)+1))
      (runRows (B+1) M K s (ws.map (fun w v => w.getD v.1 0))) F v := by
  induction ws generalizing s u F with
  | nil => exact hF v hv
  | cons w ws ih =>
    simp only [forwardFast,List.map_cons,forwardNat,runRows]
    have hn : (2:ℕ)^(B+1)=2*2^B := by rw [pow_succ,mul_comm]
    refine ih (s+1) _ (fun a ha => hw _ (by simp [ha])) ?_ _ ?_
    · rw [hn] at hu ⊢
      exact forwardStage_shape (hn ▸ hw w (by simp)) hu
    · intro j hj
      rw [forwardStage_get (hw w (by simp)) hu hj]
      unfold pushNat
      apply sum_congr rfl
      intro k hk
      rw [hF k (mem_runSet.mp hk)]
      rfl

#print axioms forwardFast_get
end GBLinnikGatedForward
