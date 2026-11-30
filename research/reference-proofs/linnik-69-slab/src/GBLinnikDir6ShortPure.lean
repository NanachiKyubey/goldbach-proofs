import GBLinnikDir6PureSharedPower
import GBLinnikDir6RoundedCheckpoint

namespace GBLinnikDir6.ShortPure

structure State where
  half : List Nat
  left : List Nat
  right : List Nat

def dup : List Nat → List Nat
  | [] => []
  | a::l => a::a::dup l

def weighted (a d : Nat) (e : List Nat) : List Nat := e.map (fun x => up (a*x) d)

def side (R K s : Nat) (e : List Nat) (u : Nat) : List Nat :=
  (List.range (R+1)).map fun k =>
    ((if 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K) then e.getD (k-1) 0 else 0) +
      (if k=R then e.getD R 0 else 0)) + (if k=1 then u else 0)

def parent (H d : Nat) (w : List Nat) (u : State) (e₀ e₁ : List Nat) : List Nat :=
  ((List.zipWith (fun a p => up (a*p) d) w (dup u.half)).set 0 e₀.sum).set (2*H-1) e₁.sum

def step (H R d K s : Nat) (w : List Nat) (u : State) : State :=
  let e₀ := weighted (w.getD 0 0) d u.left
  let e₁ := weighted (w.getD (2*H-1) 0) d u.right
  let P := parent H d w u e₀ e₁
  ⟨List.zipWith (·+·) (P.take H) (P.drop H),
    side R K s e₀ (P.getD H 0), side R K s e₁ (P.getD (H-1) 0)⟩

def run (H R d K : Nat) : Nat → List (List Nat) → State → State
  | _, [], u => u
  | s,w::ws,u => run H R d K (s+1) ws (step H R d K s w u)

def root (H R z : Nat) : State :=
  let e := (List.range (R+1)).map (fun j => if j=1 then z else 0)
  ⟨List.replicate H z,e,e⟩

def term (w : List Nat) : List Nat := w.map (fun n => 2*n)
def endValue (H : Nat) (w : List Nat) (u : State) : Nat :=
  let e₀ := weighted (w.getD 0 0) 1 u.left
  let e₁ := weighted (w.getD (2*H-1) 0) 1 u.right
  (parent H 1 w u e₀ e₁).sum

def ck (u v : State) : Bool :=
  vecCheck u.half v.half && (vecCheck u.left v.left && vecCheck u.right v.right)

def w2 (w : List Nat) : List Nat := pureSharedPower 2 w
def w3 (w : List Nat) : List Nat := pureSharedPower 3 w
def prefRows (n : Nat) (w : List Nat) : List (List Nat) := w :: w2 w :: List.replicate n (w3 w)
def coreRows (n : Nat) (w : List Nat) : List (List Nat) := List.replicate n (w3 w)
def tailRows (L0 L : Nat) (w : List Nat) : List (List Nat) := List.replicate (L-L0) (w3 w) ++ [w2 w]
def ff (M K s : Nat) (ws : List (List Nat)) (u : State) : State := run 2048 (M-12+1) scale K s ws u
def start (M : Nat) : State := root 2048 (M-12+1) (2^48)
def small (L0 L M K : Nat) (w : List Nat) (u : State) : Nat :=
  endValue 2048 (term w) (ff M K (L0-1) (tailRows L0 L w) u)

abbrev Block := (Nat × Nat × Nat × Nat × Nat × Int × Nat)
def unzig (n : Nat) : Int := if n%2=0 then ((n/2:Nat):Int) else -(((n+1)/2:Nat):Int)
def decPacket (mode bits : Nat) : Nat → Int → Int → Nat → List Nat
  | 0, _, _, _ => []
  | k+1, a, d, v =>
    let t := unzig (v % (2^bits))
    let e := if mode=1 then t else d+t
    (a+e).toNat :: decPacket mode bits k (a+e) e (v / 2^bits)
def decBlock (x : Block) : List Nat :=
  let (s,len,mode,bits,a,d,v) := x
  let rows :=
    if len=0 then []
    else if mode=0 then
      (List.range len).map (fun j => (v >>> (j*bits)) % 2^bits)
    else if mode=1 then
      a :: decPacket mode bits (len-1) (a:Int) 0 v
    else if len=1 then [a]
    else a :: ((a:Int)+d).toNat :: decPacket mode bits (len-2) ((a:Int)+d) d v
  rows.map (fun y => y<<<s)
def decode (xs : List Block) : List Nat := xs.flatMap decBlock

end GBLinnikDir6.ShortPure
