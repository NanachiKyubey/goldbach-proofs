
namespace GBLinnikGuardedKernel
structure State where
  main : List Nat
  left : List Nat
  right : List Nat

def ceil (x d : Nat) : Nat := (x+(d-1))/d

def duplicate : List Nat → List Nat
  | [] => []
  | a::l => a::a::duplicate l

def pairs (u : List Nat) (H : Nat) : List Nat :=
  duplicate (List.zipWith (·+·) (u.take H) (u.drop H))

def stay (i d R K s k : Nat) (w e : List Nat) : Nat :=
  let g := fun j => ceil (w.getD i 0*e.getD j 0) d
  (if 0<k ∧ k≤R ∧ ¬(k=R ∧ s+2-R≤K) then g (k-1) else 0) +
    (if k=R then g R else 0)

def spend (i d R : Nat) (w e : List Nat) : Nat :=
  ((e.take (R+1)).map (fun u => ceil (w.getD i 0*u) d)).sum

def table (N R d : Nat) (w : List Nat) (u : State) : List Nat :=
  ((List.zipWith (fun a p => ceil (a*p) d) w u.main).set 0
    (spend 0 d R w u.left)).set (N-1) (spend (N-1) d R w u.right)

def stage (H R d K s : Nat) (w : List Nat) (u : State) : State :=
  let P := table (2*H) R d w u
  let l := (List.range (R+1)).map (fun j => stay 0 d R K s j w u.left +
    (if j=1 then P.getD H 0 else 0))
  let r := (List.range (R+1)).map (fun j => stay (2*H-1) d R K s j w u.right +
    (if j=1 then P.getD (H-1) 0 else 0))
  ⟨pairs P H,l,r⟩

def forward (H R d K : Nat) : Nat → List (List Nat) → State → State
  | _, [], u => u
  | s, w::ws, u => forward H R d K (s+1) ws (stage H R d K s w u)

def listCheck : List Nat → List Nat → Bool
  | [],[] => true
  | a::as,b::bs => decide (a≤b) && listCheck as bs
  | _,_ => false

def checked (u v : State) : Bool :=
  listCheck u.main v.main && (listCheck u.left v.left && listCheck u.right v.right)

def init (N R z : Nat) : State :=
  let e := (List.range (R+1)).map (fun j => if j=1 then z else 0)
  ⟨List.replicate N z,e,e⟩

def powWeight (m w : Nat) : Nat := ceil (2^m*w^(m+1)) ((2^60)^m)

def mid (w : List Nat) (n : Nat) : List (List Nat) :=
  List.replicate n (w.map (powWeight 2))

def start (w : List Nat) (n : Nat) : List (List Nat) :=
  w :: w.map (powWeight 1) :: mid w n

def finish (w : List Nat) (n : Nat) : List (List Nat) :=
  mid w n ++ [w.map (powWeight 1)]

def terminal (H R K s : Nat) (rows : List (List Nat)) (w : List Nat) (u : State) : Nat :=
  (table (2*H) R 1 (w.map (fun n => 2*n)) (forward H R (2^60) K s rows u)).sum

def unpack (l : List (Nat × List Nat)) : List Nat :=
  l.flatMap (fun (s,m) => m.map (fun v => v*2^s))

end GBLinnikGuardedKernel

