import GBLinnikShortQ0Input
namespace GBLinnikShortQ0Numeric
open GBLinnikShortQ0Input
def ceilDiv (n d : Nat) := (n+(d-1))/d
def pairSums : List Nat → List Nat
  | a :: b :: xs => (a+b) :: pairSums xs
  | _ => []
def keep (R K s r : Nat) (u : List Nat) : Nat :=
  if r+1=R ∧ s+2-R≤K then 0 else u.getD (min R (r+1)) 0

def mirrorList (u : List Nat) : List Nat := u++u.reverse
structure Half where
  main : List Nat
  edge : List Nat



def Half.stage (R d K s : Nat) (w : List Nat) (u : Half) : Half :=
  let p := mirrorList (pairSums u.main)
  let edge := (List.range (R+1)).map (fun r => ceilDiv
    (w.getD 0 0*(u.main.getD 1 0+keep R K s r u.edge)) d)
  let mid := List.zipWith (fun a z => ceilDiv (a*z) d) w p
  ⟨mid.set 0 (edge.getD 1 0),edge⟩


def Half.ofList (R : Nat) (u : List Nat) : Half :=
  ⟨u,List.replicate (R+1) (u.getD 0 0)⟩

def Half.backward (R d K : Nat) : Nat → List (List Nat) → Half → Half
  | _, [], f => f
  | s, w::ws, f => (backward R d K (s+1) ws f).stage R d K s w

def total (L R M K : Nat) (a b c : List Nat) : Nat :=
  let ps := a :: b :: List.replicate (L-4) c ++ [b]
  let seed := Half.ofList R (a.map (2*·))
  2*(Half.backward R (2^80) K 1 ps seed).main.sum

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem total_0_71 : total 71 27 35 38 w00 w01 w02 = 3045736529452739220788121964240326560214151658 := by
  decide +kernel

#print axioms total_0_71
end GBLinnikShortQ0Numeric
