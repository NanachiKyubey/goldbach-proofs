import Init

namespace GBLinnikDir13Pure

def scale : Nat := 2^60
def trigScale : Nat := 2^64
def count : Nat := 2048

def ceilDiv (a b : Nat) : Nat := (a+(b-1))/b

def pairSums : List Nat → List Nat
  | a::b::xs => (a+b)::pairSums xs
  | _ => []

def listStep (w v : List Nat) : List Nat :=
  let p := pairSums v
  List.zipWith (fun a b => a*b) w (p++p)

def listSchedule (Ws : List (List Nat)) (v : List Nat) : List Nat :=
  Ws.foldr listStep v

def bodyIterate (w : List Nat) (v : List Nat) : Nat → List Nat
  | 0 => v
  | n+1 => listStep w (bodyIterate w v n)

def normalizedVector (v : List Nat) : List Nat :=
  let m := v.foldl max 0
  v.map (fun n => max 1 (ceilDiv ((2^104)*n) m))

def vectorIterate (w : List Nat) (v : List Nat) : Nat → List Nat
  | 0 => normalizedVector v
  | n+1 => normalizedVector (listStep w (vectorIterate w v n))

def natCmp (a b : Nat) (x y : List Nat) : Bool :=
  (List.zipWith (fun u v => decide (u*a≤b*v)) x y).all id

structure RawRecipe where
  em1 : List Nat
  em2 : List Nat
  em3 : List Nat
  body : List Nat
  ep2 : List Nat
  ep1 : List Nat
  ep0 : List Nat
  steps : Nat
  muNum : Nat
  lamNum : Nat
  finalizer : Nat
  beta : Nat

def RawRecipe.pre (r : RawRecipe) : List (List Nat) := [r.em1,r.em2,r.em3]
def RawRecipe.post (r : RawRecipe) : List (List Nat) := [r.ep2,r.ep1,r.ep0]
def RawRecipe.tail (r : RawRecipe) : List Nat := listSchedule r.post (List.replicate count 1)
def RawRecipe.vector (r : RawRecipe) : List Nat := vectorIterate r.body r.tail r.steps

def muDen : Nat := 10^100
def lamDen : Nat := 10^12
def startup : Nat := 36

def RawRecipe.starts (r : RawRecipe) : Bool :=
  let v := r.vector
  natCmp muDen (r.muNum*scale^(startup+3)) (bodyIterate r.body r.tail startup) v

def RawRecipe.eigen (r : RawRecipe) : Bool :=
  let v := r.vector
  natCmp lamDen (r.lamNum*scale) (listStep r.body v) v

def RawRecipe.final (r : RawRecipe) : Bool :=
  decide ((listSchedule r.pre r.vector).sum≤r.finalizer*scale^3*count)

def RawRecipe.valid (r : RawRecipe) : Bool :=
  [r.em1,r.em2,r.em3,r.body,r.ep2,r.ep1,r.ep0].all (fun w => decide (w.length=count)) &&
  r.starts && r.eigen && r.final && decide (r.muNum*r.finalizer≤muDen*r.beta)

def cap (r : RawRecipe) (K : Nat) : Nat :=
  ceilDiv (r.beta * r.lamNum^(K-5-startup)) (lamDen^(K-5-startup))

theorem normalizedVector_length (v : List Nat) : (normalizedVector v).length=v.length := by
  simp [normalizedVector]

theorem bodyIterate_eq (w : List Nat) (v : List Nat) (n : Nat) :
    bodyIterate w v n = listSchedule (List.replicate n w) v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bodyIterate, listSchedule, List.replicate_succ, ih]

def gridX (N j : Nat) : Nat := (2*314159265358979323846*j*trigScale)/(10^20*N)

def advance (S X k : Nat) (v : Nat × Nat) : Nat × Nat :=
  (v.1*X/(S*(k+1)),ceilDiv (v.2*X) (S*(k+1)))

def chooseBound (v : Nat × Nat) (positive : Bool) : Int :=
  if positive then (v.2:Int) else -((v.1:Int))

structure TrigBounds where
  current : Nat × Nat
  c : Int
  s : Int

def trigBounds (S X : Nat) (flip : Bool) : Nat → TrigBounds
  | 0 => ⟨(S,S),0,0⟩
  | n+1 =>
    let v := trigBounds S X flip n
    let b := decide (n%2=0) != flip
    let o := advance S X (2*n) v.current
    ⟨advance S X (2*n+1) o, v.c+chooseBound v.current b, v.s+chooseBound o b⟩

def trigInput (N j : Nat) : (Rat × Rat) × (Rat × Rat) :=
  let l := trigBounds trigScale (gridX N j) true 24
  let u := trigBounds trigScale (gridX N j) false 24
  ((((-l.c-2:Int):Rat)/trigScale, ((-l.s-2:Int):Rat)/trigScale),
    (((u.c+2:Int):Rat)/trigScale, ((u.s+2:Int):Rat)/trigScale))

def project (p q : Rat) (l u : Rat × Rat) : Rat × Rat :=
  (p*(if 0≤p then l.1 else u.1)+q*(if 0≤q then l.2 else u.2),
   p*(if 0≤p then u.1 else l.1)+q*(if 0≤q then u.2 else l.2))

def directionCap (p q : Rat) (x y : (Rat×Rat)×(Rat×Rat)) : Rat :=
  let u := (project p q x.1 x.2).2
  let v := (project p q y.1 y.2).2
  let a := project q (-p) x.1 x.2
  let b := project q (-p) y.1 y.2
  min 1 (if 0≤a.1 ∧ 0≤b.1 then v
    else if a.2≤0 ∧ b.2≤0 then u
    else if u≤0 ∧ v≤0 then max u v else 1)

def box (x y : (Rat×Rat)×(Rat×Rat)) : (Rat×Rat)×(Rat×Rat) :=
  ((-directionCap (-1) 0 x y,directionCap 1 0 x y),
   (-directionCap 0 (-1) x y,directionCap 0 1 x y))

def quad (w e l u : Rat) : Rat :=
  if w=0 then max (e*l) (e*u)
  else
    let c := max l (min u (3*e/(4*w)-1/2))
    w/2-(2*w/3)*(c+1/2)^2+e*c

def boxCap (w e : Rat) (p : (Rat×Rat)×(Rat×Rat)) : Rat :=
  let W := (24/25:Rat)*w
  let E := (24/25:Rat)*e
  let F := (7/25:Rat)*w
  let H := (7/25:Rat)*(w/2-3*e/2)
  let atSin := fun s => quad W (E+F*s) p.1.1 p.1.2 + H*s
  max (atSin p.2.1) (atSin p.2.2)

structure ExpBounds where
  current : Nat × Nat
  upper : Int

def expBounds (S X : Nat) (negative : Bool) : Nat → ExpBounds
  | 0 => ⟨(S,S),0⟩
  | n+1 =>
    let v := expBounds S X negative n
    ⟨advance S X n v.current,v.upper+chooseBound v.current (!negative || decide (n%2=0))⟩

def iceil (u : Rat) : Int := -(-u).floor

def roundedCap (u : Rat) : Rat :=
  max (-1) (min 1 (((iceil (u*scale)):Rat)/scale))

def expUnits (z : Int) : Nat :=
  ((expBounds trigScale z.natAbs (decide (z<0)) 16).upper +
    ceilDiv (trigScale*17) (20922789888000*16)).toNat

def weight (t u : Rat) : Nat :=
  let z := iceil (t*roundedCap u*trigScale/16)
  ceilDiv ((expUnits z)^16*scale) (2*trigScale^16)

def pointWeight (N : Nat) (t w e : Rat) (j : Nat) : Nat :=
  weight t (boxCap w e (box (trigInput N j) (trigInput N (j+1))))


def linearCheck (f : Nat → Nat) (j : Nat) : List Nat → Bool
  | [] => true
  | a::as => decide (f j≤a) && linearCheck f (j+1) as

theorem linearCheck_at (f : Nat → Nat) (xs : List Nat) {i j : Nat}
    (h : linearCheck f j xs=true) (hi : i<xs.length) : f (j+i)≤xs.getD i 0 := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    simp only [linearCheck,Bool.and_eq_true] at h
    cases i with
    | zero => simpa using (of_decide_eq_true h.1 : f j≤a)
    | succ i =>
      have hl : i<xs.length := by simpa using hi
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using ih h.2 hl

def phaseBlock (N : Nat) (t w e : Rat) (start size : Nat) (W : List Nat) : Bool :=
  linearCheck (pointWeight N t w e) start ((W.drop start).take size)

theorem checkedAt {N : Nat} {t w e : Rat} {start len : Nat} {W : List Nat}
    (h : phaseBlock N t w e start len W=true) {j : Nat}
    (a : start≤j) (b : j<start+len) (hW : j<W.length) :
    pointWeight N t w e j≤W.getD j 0 := by
  unfold phaseBlock at h
  have hl : j-start<((W.drop start).take len).length := by
    simp only [List.length_take,List.length_drop]
    omega
  have hh := linearCheck_at _ _ h hl
  simp only [List.getD,List.getElem?_take_of_lt (show j-start<len by omega),
    List.getElem?_drop,Nat.add_sub_of_le a] at hh
  exact hh

def weights (N : Nat) (t w e : Rat) : List Nat :=
  let U := (List.range (N+1)).map (trigInput N)
  let boxes := List.zipWith box U U.tail
  boxes.map (fun p => weight t (boxCap w e p))

def makeRecipe (t : Rat) (n mu lam q beta : Nat) : RawRecipe :=
  ⟨weights count t (1/3) (-1/9),weights count t (2/3) (-1/9),weights count t 1 (-1/9),
   weights count t 1 0, weights count t (2/3) (1/9), weights count t (1/3) (1/9),
   weights count t 0 (1/9),n,mu,lam,q,beta⟩

end GBLinnikDir13Pure
