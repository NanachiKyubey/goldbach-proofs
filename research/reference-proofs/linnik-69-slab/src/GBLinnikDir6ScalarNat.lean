import Init

namespace GBLinnikDir6.ScalarNat

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def term (x y k : Nat) := x^k*y^(23-k)*(fact 23/fact k)
def den (y : Nat) := y^23 * fact 23

def pol (x y : Nat) := ((List.range 24).map (term x y)).sum

/-- `x/y` is the reduced or unreduced rational input divided by 128.
`e/f` is the actual polygon epsilon (not multiplied by the directional weight). -/
def check (U A x y e f : Nat) : Bool :=
  decide (0<y) && decide (0<f) &&
    decide (A*den y ≤ 10^11*pol x y) &&
    decide (U*1411*(10^11)^128*f ≤ 3*e*A^128)

end GBLinnikDir6.ScalarNat

namespace GBLinnikDir6.ScalarNat
structure Packet where
  U : Nat
  A : Nat
  x : Nat
  y : Nat
  e : Nat
  f : Nat
  deriving Inhabited
def Packet.checked (s : Packet) : Bool := check s.U s.A s.x s.y s.e s.f
end GBLinnikDir6.ScalarNat
