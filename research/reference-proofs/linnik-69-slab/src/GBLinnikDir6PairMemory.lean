import GBLinnikDir6RoundedRange

namespace GBLinnikDir6

def pairedFuse : List Nat → List Nat → List Nat
  | w::w'::ws, a::a'::as =>
      (up (w*a) scale + up (w'*a') scale) :: pairedFuse ws as
  | _, _ => []

def pairedAdvance (ws p : List Nat) : List Nat := pairedFuse ws (p++p)

def pairedBody (w u : List Nat) : Nat → List Nat
  | 0 => u
  | n+1 => pairedAdvance w (pairedBody w u n)

def pairedFinish (w1 w2 u : List Nat) : Nat :=
  (pairedAdvance w1 (pairedAdvance w2 u)).sum

def pairedStart (B : Nat) (w1 w2 : List Nat) : List Nat :=
  pairedAdvance w2 (pairedAdvance w1 (List.replicate (2^B) (2*scale)))

end GBLinnikDir6
