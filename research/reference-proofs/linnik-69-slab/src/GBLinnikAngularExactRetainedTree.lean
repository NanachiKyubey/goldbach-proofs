import GBLinnikAngularExactRetainedSqCheck
open Finset
namespace GBLinnikAngularExactRetained
open GBLinnikAngularFiniteRadii GBLinnikAngularSharedGrid GBLinnikAngularRotationFixed

inductive RotateTree where
  | leaf : ℤ×ℤ → RotateTree
  | split : ℕ → RotateTree → RotateTree → RotateTree
  deriving Inhabited

def RotateTree.get : RotateTree → ℕ → ℤ×ℤ
  | .leaf z, _ => z
  | .split k l r, b => if b<k then l.get b else r.get b

def treeXY (tab : RotateTree) (q a : ℕ) (L : List (ℕ×ℕ)) : ℤ×ℤ :=
  ((L.map fun e => (e.2:ℤ)*(tab.get (a*e.1%q)).1).sum,
   (L.map fun e => (e.2:ℤ)*(tab.get (a*e.1%q)).2).sum)

theorem treeXY_eq (T : RotateTree) (tab : Array (ℤ×ℤ)) (q a : ℕ) (L : List (ℕ×ℕ))
    (hq : 0<q) (hT : ∀ i<q, T.get i=tab[i]!) :
    treeXY T q a L=pairXY tab q a L := by
  unfold treeXY pairXY
  apply Prod.ext <;> simp only
  all_goals
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    rw [hT _ (Nat.mod_lt _ hq)]

def treeOkAt (tab : RotateTree) (K q : ℕ) (L : List (ℕ×ℕ))
    (a : ℕ) (p : ℕ×ℕ) : Prop :=
  q.Coprime a → let v := treeXY tab q a L;
    radOk v K 0 p.1 ∧ radOk v K 1 p.2

instance (tab : RotateTree) (K q : ℕ) (L : List (ℕ×ℕ)) (a : ℕ) (p : ℕ×ℕ) :
    Decidable (treeOkAt tab K q L a p) := by unfold treeOkAt; dsimp only; infer_instance

theorem treeRaw_eq (T : RotateTree) (tab : Array (ℤ×ℤ)) (K d q a : ℕ) (L : List (ℕ×ℕ))
    (hq : 0<q) (hT : ∀ i<q, T.get i=tab[i]!) (p : ℕ×ℕ)
    (hc : q.Coprime a) (hP : treeOkAt T K q L a p) :
    rawEnv (pairXY tab q a L) K d q = rawGiven K d q p := by
  have hp := hP hc
  rw [treeXY_eq T tab q a L hq hT] at hp
  exact rawGiven_eq _ _ _ _ _ _ hp.1 hp.2

def treePacket (T : RotateTree) (K q : ℕ) (L : List (ℕ×ℕ))
    (lo : ℕ) (P : List (ℕ×ℕ)) : Prop :=
  (P.zipIdx lo).all (fun p => decide (treeOkAt T K q L p.2 p.1))=true

instance (T : RotateTree) (K q : ℕ) (L : List (ℕ×ℕ)) (lo : ℕ) (P : List (ℕ×ℕ)) :
    Decidable (treePacket T K q L lo P) := by unfold treePacket; infer_instance

def packetNum (K d q lo : ℕ) (P : List (ℕ×ℕ)) : ℕ :=
  ((P.zipIdx lo).map fun p => if q.Coprime p.2 then rawGiven K d q p.1 else 0).sum

theorem packet_eq (T : RotateTree) (tab : Array (ℤ×ℤ)) (K d q : ℕ) (L : List (ℕ×ℕ))
    (hq : 0<q) (hT : ∀ i<q, T.get i=tab[i]!) (lo : ℕ) (P : List (ℕ×ℕ))
    (h : treePacket T K q L lo P) :
    pairRange tab K d q L lo P.length = packetNum K d q lo P := by
  unfold pairRange packetNum
  rw [← List.zipIdx_map_snd lo P,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply]
  by_cases hpC : q.Coprime p.2
  · simp only [if_pos hpC]
    exact treeRaw_eq T tab K d q p.2 L hq hT p.1 hpC
      (of_decide_eq_true (List.all_eq_true.mp h p hp))
  · simp only [if_neg hpC]

end GBLinnikAngularExactRetained
