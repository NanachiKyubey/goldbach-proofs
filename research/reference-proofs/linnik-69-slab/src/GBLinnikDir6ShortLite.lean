import GBLinnikDir6ShortPrefix

namespace GBLinnikDir6ShortCore
set_option maxHeartbeats 30000
open GBLinnikTransfer GBLinnikGateFree GBLinnikGatedFast GBLinnikGatedForward

def weighted (a d : ℕ) (e : List ℕ) : List ℕ := e.map (fun x => ceilDiv (a*x) d)

theorem weighted_get (a d : ℕ) (e : List ℕ) (i : ℕ) :
    (weighted a d e).getD i 0 = ceilDiv (a*e.getD i 0) d := by
  unfold weighted
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases he:e[i]?
  · simp only [Option.map_none,Option.getD_none,Nat.mul_zero,ceilDiv,Nat.zero_add]
    cases d with
    | zero => rfl
    | succ d => exact (Nat.div_eq_of_lt (by omega)).symm
  · simp

def nextSide (R K s : ℕ) (e : List ℕ) (u : ℕ) : List ℕ :=
  (List.range (R+1)).map fun k =>
    ((if 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K) then e.getD (k-1) 0 else 0) +
      (if k=R then e.getD R 0 else 0)) + (if k=1 then u else 0)

def weightedMain (H d : ℕ) (w : List ℕ) (u : Fast) (e₀ e₁ : List ℕ) : List ℕ :=
  ((List.zipWith (fun a p => ceilDiv (a*p) d) w u.main).set 0 e₀.sum).set (2*H-1) e₁.sum

def stageLite (H R d K s : ℕ) (w : List ℕ) (u : Fast) : Fast :=
  let e₀ := weighted (w.getD 0 0) d u.left
  let e₁ := weighted (w.getD (2*H-1) 0) d u.right
  let P := weightedMain H d w u e₀ e₁
  ⟨forwardPairs P H,nextSide R K s e₀ (P.getD H 0),nextSide R K s e₁ (P.getD (H-1) 0)⟩

theorem nextSide_eq (i R d K s : ℕ) (w e : List ℕ) (u : ℕ) :
    nextSide R K s (weighted (w.getD i 0) d e) u =
    (List.range (R+1)).map (fun k => directStay i d R K s k w e + (if k=1 then u else 0)) := by
  unfold nextSide directStay
  simp only [weighted_get]

theorem stageLite_eq {H R d K s : ℕ} (w : List ℕ) {u : Fast}
    (h : Fast.shaped (2*H) R u) :
    stageLite H R d K s w u = forwardDirectStage H R d K s w u := by
  have ht {e : List ℕ} (ha : e.length=R+1) : e.take (R+1)=e := by rw [←ha,List.take_length]
  unfold stageLite forwardDirectStage
  simp only [nextSide_eq]
  simp only [weightedMain,directTable,directSpend,ht h.2.1,ht h.2.2,weighted]

def forwardLite (H R d K : ℕ) : ℕ → List (List ℕ) → Fast → Fast
  | _, [], u => u
  | s,w::ws,u => forwardLite H R d K (s+1) ws (stageLite H R d K s w u)

theorem forwardLite_eq {H R d K s : ℕ} (rs : List (List ℕ)) (u : Fast)
    (hw : ∀ w∈rs,w.length=2*H) (hu : Fast.shaped (2*H) R u) :
    forwardLite H R d K s rs u=forwardDirect H R d K s rs u := by
  induction rs generalizing s u with
  | nil => rfl
  | cons w ws ih =>
    simp only [forwardLite,forwardDirect,stageLite_eq w hu]
    apply ih _ (fun v hv => hw v (by simp [hv]))
    rw [forwardDirectStage_eq w hu]
    exact forwardStage_shape (hw w (by simp)) hu

def ffL (M K s : ℕ) (ws : List (List ℕ)) (u : Fast) : Fast :=
  forwardLite 2048 (M-12+1) scale K s ws u
theorem ffL_eq {M K s : ℕ} {ws : List (List ℕ)} {u : Fast}
    (hw : ∀ x∈ws,x.length=4096) (hu : Fast.shaped 4096 (M-12+1) u) :
    ffL M K s ws u=ffD M K s ws u := forwardLite_eq ws u hw hu

end GBLinnikDir6ShortCore
#print axioms GBLinnikDir6ShortCore.ffL_eq
