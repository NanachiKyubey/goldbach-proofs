import GBLinnikGatedForwardFastMono
open Finset
namespace GBLinnikGatedForward
open GBLinnikTransfer GBLinnikGatedFast

def directStay (i d R K s k : ℕ) (w e : List ℕ) : ℕ :=
  let g := fun j => ceilDiv (w.getD i 0*e.getD j 0) d
  ((if 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K) then g (k-1) else 0)) +
    (if k=R then g R else 0)

theorem directStay_eq (i d R K s k : ℕ) (w e : List ℕ) :
    directStay i d R K s k w e=staySpend i d R K s k w e := by
  let g := fun j => ceilDiv (w.getD i 0*e.getD j 0) d
  have hc (j : ℕ) (hj : j≤R) :
      (¬(j+1=R ∧ s+2-R≤K) ∧ k=min R (j+1)) ↔
        ((0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)) ∧ j=k-1) ∨ (k=R ∧ j=R) := by
    by_cases h : j<R
    · rw [min_eq_right (by omega : j+1≤R)]
      omega
    · rw [min_eq_left (by omega : R≤j+1)]
      omega
  have hd (j : ℕ) (hj : j≤R) :
      (if ¬(j+1=R ∧ s+2-R≤K) ∧ k=min R (j+1) then g j else 0)=
      (if (0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)) ∧ j=k-1 then g j else 0)+
        (if k=R ∧ j=R then g j else 0) := by
    let A := (0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)) ∧ j=k-1
    let B := k=R ∧ j=R
    have h := hc j hj
    by_cases hA : A <;> by_cases hB : B
    · exfalso
      dsimp only [A] at hA
      dsimp only [B] at hB
      omega
    · have hC := h.mpr (Or.inl hA)
      rw [if_pos hC,if_pos hA,if_neg hB,add_zero]
    · have hC := h.mpr (Or.inr hB)
      rw [if_pos hC,if_neg hA,if_pos hB,zero_add]
    · have hC : ¬(¬(j+1=R ∧ s+2-R≤K) ∧ k=min R (j+1)) :=
        fun hy => (h.mp hy).elim hA hB
      rw [if_neg hC,if_neg hA,if_neg hB,zero_add]
  unfold directStay staySpend
  change ((if 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K) then g (k-1) else 0) +
      (if k=R then g R else 0)) = ∑ j∈range (R+1),
    if ¬(j+1=R ∧ s+2-R≤K) ∧ k=min R (j+1) then g j else 0
  rw [sum_congr rfl (fun j hj => hd j (Nat.le_of_lt_succ (mem_range.mp hj))),
    Finset.sum_add_distrib]
  by_cases h : 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)
  · have hk : k-1 ∈ range (R+1) := mem_range.mpr (by omega)
    rw [if_pos h]
    have ha : ∀ j : ℕ, ((0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)) ∧ j=k-1) ↔ j=k-1 :=
      fun _ => ⟨And.right,fun x => ⟨h,x⟩⟩
    simp only [ha,sum_ite_eq',hk,ite_true]
    by_cases hR : k=R <;> simp [hR]
  · rw [if_neg h,zero_add]
    have ha : ∀ j : ℕ, ¬((0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K)) ∧ j=k-1) := fun _ x => h x.1
    simp only [ha,ite_false,sum_const_zero,zero_add]
    by_cases hR : k=R <;> simp [hR]

def directSpend (i d R : ℕ) (w e : List ℕ) : ℕ :=
  ((e.take (R+1)).map (fun u => ceilDiv (w.getD i 0*u) d)).sum

theorem directSpend_eq (i d R : ℕ) (w e : List ℕ) (he : e.length=R+1) :
    directSpend i d R w e=edgeSpend i d w e R := by
  unfold directSpend edgeSpend
  rw [←he,List.take_length]
  rw [←Fin.sum_univ_eq_sum_range (fun j => ceilDiv (w.getD i 0*e.getD j 0) d)]
  rw [←List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_map,List.getElem_ofFn]
    have hj : j<e.length := by simpa using h1
    change ceilDiv (w.getD i 0 * e[j]) d = ceilDiv (w.getD i 0 * e.getD j 0) d
    rw [List.getD_eq_getElem _ 0 hj]

def directTable (N R d : ℕ) (w : List ℕ) (u : Fast) : List ℕ :=
  ((List.zipWith (fun a p => ceilDiv (a*p) d) w u.main).set 0
    (directSpend 0 d R w u.left)).set (N-1) (directSpend (N-1) d R w u.right)

theorem directTable_eq {N R d : ℕ} (w : List ℕ) {u : Fast} (hu : Fast.shaped N R u) :
    directTable N R d w u=parentTable N R d w u := by
  unfold directTable parentTable
  rw [directSpend_eq _ _ _ _ _ hu.2.1,directSpend_eq _ _ _ _ _ hu.2.2]

def forwardDirectStage (H R d K s : ℕ) (w : List ℕ) (u : Fast) : Fast :=
  let P := directTable (2*H) R d w u
  let l := (List.range (R+1)).map (fun j => directStay 0 d R K s j w u.left +
    (if j=1 then P.getD H 0 else 0))
  let r := (List.range (R+1)).map (fun j => directStay (2*H-1) d R K s j w u.right +
    (if j=1 then P.getD (H-1) 0 else 0))
  ⟨forwardPairs P H,l,r⟩

theorem forwardDirectStage_eq {H R d K s : ℕ} (w : List ℕ) {u : Fast} (hu : Fast.shaped (2*H) R u) :
    forwardDirectStage H R d K s w u=forwardStage H R d K s w u := by
  simp only [forwardDirectStage,forwardStage,directTable_eq w hu,directStay_eq]

def forwardDirect (H R d K : ℕ) : ℕ → List (List ℕ) → Fast → Fast
  | _, [], u => u
  | s, w::ws, u => forwardDirect H R d K (s+1) ws (forwardDirectStage H R d K s w u)

theorem forwardDirect_eq {H R d K s : ℕ} (ws : List (List ℕ)) (u : Fast)
    (hw : ∀ w∈ws,w.length=2*H) (hu : Fast.shaped (2*H) R u) :
    forwardDirect H R d K s ws u=forwardFast H R d K s ws u := by
  induction ws generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [forwardDirect,forwardFast,forwardDirectStage_eq w hu]
    exact ih _ (fun v hv => hw v (by simp [hv])) (forwardStage_shape (hw w (by simp)) hu)

#print axioms forwardDirect_eq
end GBLinnikGatedForward
