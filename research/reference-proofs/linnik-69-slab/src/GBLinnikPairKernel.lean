
namespace GBLinnikPairKernel
def scale : Nat := 2^60
def up (a d : Nat) : Nat := (a+(d-1))/d
def w2 (xs : List Nat) : List Nat := xs.map (fun w => up (2*w*w) scale)
def w3 (xs : List Nat) : List Nat := xs.map (fun w => up (4*w^3) (scale^2))
def fuse : List Nat → List Nat → List Nat
  | w::v::ws, a::b::as => (up (w*a) scale + up (v*b) scale) :: fuse ws as
  | _, _ => []
def advance (w p : List Nat) : List Nat := fuse w (p++p)
def body (w u : List Nat) : Nat → List Nat
  | 0 => u
  | n+1 => advance w (body w u n)
def finish (a b u : List Nat) : Nat := (advance a (advance b u)).sum
def start (B : Nat) (a b : List Nat) : List Nat :=
  advance b (advance a (List.replicate (2^B) (2*scale)))
def scan (a b c : List Nat) (count : Nat) (u : List Nat) : List Nat :=
  match count with
  | 0 => []
  | n+1 => finish a b u :: scan a b c n (advance c u)
def check (B : Nat) (a b c u caps : List Nat) : Bool :=
  ((scan a b c caps.length u).zipWith
    (fun raw cap => decide (raw ≤ cap*scale*2^(B+1))) caps).all id
def vec (u v : List Nat) : Bool :=
  decide (u.length=v.length) && (u.zipWith (fun a b => decide (a≤b)) v).all id
def decode (v : List (Nat × List Nat)) : List Nat :=
  v.flatMap (fun z => z.2.map (fun n => n <<<z.1))
end GBLinnikPairKernel
