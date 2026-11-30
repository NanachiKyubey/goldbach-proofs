import Init

namespace GBLinnikAngularExactRetainedCorePure

def sh : Nat := 2^48
def denom (K : Nat) : Nat := 3*(K-2)*sh
def denA (K : Nat) : Nat := 4*(800*5*denom K)

def xy (tab : Array (Int×Int)) (q a : Nat) (L : List (Nat×Nat)) : Int×Int :=
  ((L.map fun e => (Int.ofNat e.2)*(tab[a*e.1%q]!).1).sum,
   (L.map fun e => (Int.ofNat e.2)*(tab[a*e.1%q]!).2).sum)

def sq (v : Int×Int) (K c : Nat) : Nat :=
  (5*v.1-(Int.ofNat c)*(Int.ofNat (denom K))).natAbs^2+(5*v.2).natAbs^2

def radOk (v : Int×Int) (K c R : Nat) : Bool :=
  decide (0<R ∧ (R-1)^2 ≤ sq v K c ∧ sq v K c < R^2)

def okAt (tab : Array (Int×Int)) (K q : Nat) (L : List (Nat×Nat)) (a : Nat) (p : Nat×Nat) : Bool :=
  if Nat.gcd q a = 1 then
    let v := xy tab q a L
    radOk v K 0 p.1 && radOk v K 1 p.2
  else true

def okAll (tab : Array (Int×Int)) (K q : Nat) (L : List (Nat×Nat)) (P : List (Nat×Nat)) : Bool :=
  (P.zipIdx).all (fun p => okAt tab K q L p.2 p.1)

def rawA (K d R Z e : Nat) : Nat :=
  (min (denA K) (4*(R+e)))^(12-d) * (min (denA K) (5*(Z+e)))^d

def raw (K d q : Nat) (v : Nat×Nat) : Nat :=
  let e := 8*q*800*5*3*(K-2)
  let R := 800*v.1+e
  let Z := 800*v.2+e
  let δ := 22*101*5*sh
  1000000*rawA K d R Z δ +
    123000*rawA K d R Z (2*δ) +
    1730*rawA K d R Z (3*δ) + 162*(denA K)^12

def num (K d q : Nat) (P : List (Nat×Nat)) : Nat :=
  ((P.zipIdx).map fun p => if Nat.gcd q p.2 = 1 then raw K d q p.1 else 0).sum

def den (K phi : Nat) : Nat := 1000000*(denA K)^12*phi^2

-- Validate the exponent weights using the actual modular orbit, including
-- absence of duplicates and that every source exponent is represented.
def weight (K m : Nat) : Nat :=
  if m=1 ∨ m=K then 1 else if m=2 ∨ m+1=K then 2 else 3

def res (q i : Nat) : Nat := 2^(i+1)%q
def coeff (K q b : Nat) : Nat :=
  ((List.range K).map (fun i => if res q i=b then weight K (i+1) else 0)).sum

def coeffOk (K q : Nat) (L : List (Nat×Nat)) : Bool :=
  let B := L.map Prod.fst
  decide B.Nodup &&
  (List.range K).all (fun i => B.contains (res q i)) &&
  L.all (fun e => decide (e.1∈(List.range K).map (res q) ∧ e.2=coeff K q e.1))

def cert (K d q phi cap : Nat) (tab : Array (Int×Int)) (L P : List (Nat×Nat)) : Prop :=
  coeffOk K q L = true ∧ P.length=q ∧
    okAll tab K q L P = true ∧ num K d q P * 10^12 ≤ cap*den K phi

instance (K d q phi cap : Nat) (tab : Array (Int×Int)) (L P : List (Nat×Nat)) :
    Decidable (cert K d q phi cap tab L P) := by unfold cert; infer_instance

end GBLinnikAngularExactRetainedCorePure
