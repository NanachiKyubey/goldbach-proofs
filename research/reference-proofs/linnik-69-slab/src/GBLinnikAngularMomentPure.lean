import Init
namespace GBLinnikAngularMomentPure

def weight (K m : Nat) : Nat :=
  if m=1 ∨ m=K then 1 else if m=2 ∨ m+1=K then 2 else 3

def base (K : Nat) : Nat := (3*K)^2+2

def pack (K d : Nat) : Nat :=
  ((List.range K).map (fun i => weight K (i+1)*(base K)^(2^(i+1)%d))).sum

def digit (b v i : Nat) : Nat := v / b^i % b

def energy2 (b d p : Nat) : Nat :=
  ((List.range d).map (fun r => (digit b p r)^2)).sum

def energy4 (b d pp : Nat) : Nat :=
  ((List.range d).map (fun r => (digit b pp r+digit b pp (r+d))^2)).sum

def num (A j d : Nat) : Int :=
  let b := base A
  let x := pack A d
  if j=2 then Int.ofNat (energy2 b d x) else Int.ofNat (energy4 b d (x^2))

def term (A j : Nat) (e : Nat × Int) : Int :=
  if e.2=0 then 0 else e.2*num A j e.1

def moment (A j : Nat) (W : List (Nat × Int)) : Int :=
  (W.map (term A j)).sum

theorem moment_append (A j : Nat) (x y : List (Nat × Int)) :
    moment A j (x++y) = moment A j x+moment A j y := by
  unfold moment
  rw [List.map_append,List.sum_append]

end GBLinnikAngularMomentPure
