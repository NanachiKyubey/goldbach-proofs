import Goldbach.DoubleSieve4SignAuxCompute

/-! An extra range split for the largest fixed prefixes in the DS4 data. -/

namespace Goldbach.DS4Sign

noncomputable section

local macro "nl(" n:num ")" : term => `(nat_lit $n)

/-- Check a third-cell prefix and the part of its next-cell range in `[clo, chi)`. -/
def ds4WalkSlice (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (clo chi lo s nf len : Nat)
    (cells : List Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4Walk T1 T2 T3 T4 plus nl(3)) lo s nf len cells clo chi) nl(1) (ds4MHi lo s nf))
    (ds4Leaf T1 T2 T3 T4 plus s nf len cells)

def ds4Pre2Slice (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 c3 clo chi s nf : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) false
    (ds4Loop (ds4Kids (ds4WalkSlice T1 T2 T3 T4 plus clo chi) c2 s nf nl(2) [c1, c2]
      c3 (Nat.add c3 nl(1))) nl(1) (ds4MHi c2 s nf))
    (@Bool.rec (fun _ => Bool) true (ds4Leaf T1 T2 T3 T4 plus s nf nl(2) [c1, c2]) (Nat.ble c3 c2))

/-- The sign check with the first three cells fixed and a range for the fourth cell. -/
def ds4Chunk3 (T1 : Nat) (T2 T3 T4 : List Nat) (plus : Bool) (c1 c2 c3 clo chi : Nat) : Bool :=
  ds4Loop (fun m1 =>
    ds4Loop (fun m2 =>
      @Bool.rec (fun _ => Bool) true
        (ds4Pre2Slice T1 T2 T3 T4 plus c1 c2 c3 clo chi
          (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) (Nat.add m1 m2))
        (Nat.blt (Nat.add (Nat.mul c1 m1) (Nat.mul c2 m2)) nl(641)))
      nl(1) (ds4MinN (Nat.sub nl(8) m1) (ds4MTop c2)))
    nl(1) (ds4MTop c1)

/-- The mass sum with two cells fixed and a range for the third cell. -/
def ds4RChunk3 (T1 : Nat) (T2 T3 T4 : List Nat) (b1 b2 lo hi : Nat) : Nat :=
  let smin := Nat.sub (Nat.sub nl(637) b1) b2
  let smax := Nat.sub (Nat.sub nl(640) b1) b2
  ds4LoopSum (fun b3 => ds4BoxSum (ds4RTerm5 T1 T2 T3 T4) nl(2) b3 (Nat.sub smin b3)
      (Nat.sub smax b3) [b1, b2, b3]) lo
    (ds4MinN hi (Nat.add (Nat.div smax nl(3)) nl(1)))

end

end Goldbach.DS4Sign
