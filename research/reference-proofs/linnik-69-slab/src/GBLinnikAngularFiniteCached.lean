import GBLinnikAngularFiniteAggregate
open Finset
namespace GBLinnikAngularFiniteRadii
open GBLinnikAngularRotationFixed

def rotationWith (q : ℕ) (w : ℤ × ℤ) : Array (ℤ × ℤ) :=
  ((List.replicate q ()).scanl (fun z _ => step w z) ((scale:ℤ),0)).toArray

def xyWith (tab : Array (ℤ × ℤ)) (K q a : ℕ) : ℤ × ℤ :=
  ((Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (tab[(a*2^(i+1))%q]!).1,
   (Finset.range K).sum fun i =>
      (w3 K (i+1):ℤ) * (tab[(a*2^(i+1))%q]!).2)

def radWith (x y : ℤ) (K q c : ℕ) : ℚ :=
  let X := (5*x-(c:ℤ)*(denom K:ℤ)).natAbs
  let Y := (5*y).natAbs
  ((Nat.sqrt (X^2+Y^2)+1:ℕ):ℚ)/(5*(denom K:ℚ)) + 8*(q:ℚ)/scale

def envWith (v : ℤ × ℤ) (K d q : ℕ) : ℚ :=
  let r := radWith v.1 v.2 K q 0
  let s := radWith v.1 v.2 K q 1
  let δ := δQ K
  annQ d r s δ + (123/1000)*annQ d r s (2*δ) +
    (173/100000)*annQ d r s (3*δ) + 162/1000000

def chargeWith (tab : Array (ℤ × ℤ)) (K d q : ℕ) : ℚ :=
  (∑ a ∈ aSet q, envWith (xyWith tab K q a) K d q) / ((q.totient:ℚ)^2)

theorem qCharge_cached {q K d : ℕ} {w : ℤ × ℤ} (hw : approx q = w) :
    qCharge K d q = chargeWith (rotationWith q w) K d q := by
  subst w
  rfl

end GBLinnikAngularFiniteRadii
