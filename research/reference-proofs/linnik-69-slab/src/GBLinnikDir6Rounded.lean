import Init

namespace GBLinnikDir6
def scale : Nat := 2^60

def pairs : List Nat → List Nat
  | a::b::xs => (a+b)::pairs xs
  | _ => []

def up (a d : Nat) : Nat := (a+(d-1))/d

def roundedStep (w u : List Nat) : List Nat :=
  let p := pairs u
  List.zipWith (fun a b => up (a*b) scale) w (p++p)

def roundedSchedule (B : Nat) (ws : List (List Nat)) : List Nat :=
  ws.foldr roundedStep (List.replicate (2^(B+1)) scale)

def suffix (w1 w2 : List Nat) : List Nat := roundedStep w2 (w1.map (2*·))

def finish (w1 w2 u : List Nat) : Nat := (roundedStep w1 (roundedStep w2 u)).sum

def traceRows (w1 w2 w3 : List Nat) (stride : Nat) (curr : List Nat) : List Nat :=
  match stride with
  | 0 => []
  | k+1 => finish w1 w2 curr :: traceRows w1 w2 w3 k (roundedStep w3 curr)

end GBLinnikDir6
