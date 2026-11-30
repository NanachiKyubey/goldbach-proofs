import GBLinnikDir6ShortPrefix

namespace GBLinnikDir6ShortCore

abbrev Block := (ℕ × ℕ × ℕ × ℕ × ℕ × ℤ × ℕ)

def unzig (n : ℕ) : ℤ :=
  if n%2=0 then ((n/2:ℕ):ℤ) else -(((n+1)/2:ℕ):ℤ)

def decPacket (mode bits : ℕ) : ℕ → ℤ → ℤ → ℕ → List ℕ
  | 0, _, _, _ => []
  | k+1, a, d, v =>
    let t := unzig (v % (2^bits))
    let e := if mode=1 then t else d+t
    (a+e).toNat :: decPacket mode bits k (a+e) e (v / 2^bits)

def decBlock (x : Block) : List ℕ :=
  let (s,len,mode,bits,a,d,v) := x
  let rows :=
    if len=0 then []
    else if mode=0 then
      (List.range len).map (fun j => (v >>> (j*bits)) % 2^bits)
    else if mode=1 then
      a :: decPacket mode bits (len-1) (a:ℤ) 0 v
    else if len=1 then [a]
    else a :: ((a:ℤ)+d).toNat :: decPacket mode bits (len-2) ((a:ℤ)+d) d v
  rows.map (fun y => y<<<s)

def decodeShort (xs : List Block) : List ℕ := xs.flatMap decBlock

end GBLinnikDir6ShortCore
