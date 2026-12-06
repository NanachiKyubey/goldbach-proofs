/-!
# Module 4C: the kernel checker for the transfer certificates

Core Lean only (no Mathlib), so that the data files `Linnik4CWCheck*` stay small.
Natural numbers only; signed integers are difference pairs, Gaussian integers four naturals.

A polynomial is a list of Gaussian integers (the coefficient of `z ^ i` at index `i`); a
trigonometric polynomial is a pair `(m, P)` with value `z ^ (-m) * P z` on the unit circle.

Certificate of a facet `τ = t / 2¹⁰`, `b = bn / bd` (soundness: `Goldbach.Linnik4CW`):
* `μᵢ = mᵢ / 2⁴⁰`, `fᵢ = dᵢ + |Hᵢ(z)|²`;
* `D² E⁺_w = |S_w(z)|² + 2⁻³⁹ D²` with `S_w(z) = D Σ_{j < 21} (p z)ʲ / j!`, `p = (t_x − i t_y) / 2¹¹`,
  `D = 2²²⁰ · 20!`;
* `G₁ = (m₁ D²) F₁ − 2⁴⁰ L(E⁺_{τ₁} F₂)`, `G₂ = (m₂ D²) F₂ − 2⁴⁰ L(E⁺_{τ₂} F₁)`, and
  `G = 2ᵉ (d + |H(z)|²) + R` with `2 Σ |R_k| ≤ 2ᵉ d` (sum-of-squares positivity);
* `(m₁ m₂)¹⁰⁰ 2⁶⁷ Lden¹⁰⁰ ≤ Lnum¹⁰⁰ 2⁸⁰⁰⁰` with `Lnum / Lden = Σ_{i < 32} (2b)ⁱ / i!`.
-/

namespace Goldbach.Linnik4.CW

/-- signed integer `p - n`. -/
structure Z2 where
  p : Nat
  n : Nat
deriving Inhabited

/-- Gaussian integer `(rp - rn) + i (ip - im)`. -/
structure G4 where
  rp : Nat
  rn : Nat
  ip : Nat
  im : Nat
deriving Inhabited

def G4.zero : G4 := ⟨0, 0, 0, 0⟩
def G4.one : G4 := ⟨1, 0, 0, 0⟩
def G4.ofNat (d : Nat) : G4 := ⟨d, 0, 0, 0⟩

def gadd (x y : G4) : G4 :=
  ⟨Nat.add x.rp y.rp, Nat.add x.rn y.rn, Nat.add x.ip y.ip, Nat.add x.im y.im⟩
def gsub (x y : G4) : G4 :=
  ⟨Nat.add x.rp y.rn, Nat.add x.rn y.rp, Nat.add x.ip y.im, Nat.add x.im y.ip⟩
def gneg (x : G4) : G4 := ⟨x.rn, x.rp, x.im, x.ip⟩
def gmul (x y : G4) : G4 :=
  ⟨Nat.add (Nat.add (Nat.mul x.rp y.rp) (Nat.mul x.rn y.rn)) (Nat.add (Nat.mul x.ip y.im) (Nat.mul x.im y.ip)),
   Nat.add (Nat.add (Nat.mul x.rp y.rn) (Nat.mul x.rn y.rp)) (Nat.add (Nat.mul x.ip y.ip) (Nat.mul x.im y.im)),
   Nat.add (Nat.add (Nat.mul x.rp y.ip) (Nat.mul x.rn y.im)) (Nat.add (Nat.mul x.ip y.rp) (Nat.mul x.im y.rn)),
   Nat.add (Nat.add (Nat.mul x.rp y.im) (Nat.mul x.rn y.ip)) (Nat.add (Nat.mul x.ip y.rn) (Nat.mul x.im y.rp))⟩
def gnsmul (k : Nat) (x : G4) : G4 := ⟨Nat.mul k x.rp, Nat.mul k x.rn, Nat.mul k x.ip, Nat.mul k x.im⟩
def gconj (x : G4) : G4 := ⟨x.rp, x.rn, x.im, x.ip⟩
/-- the same value with one of each pair zero. -/
def gnorm (x : G4) : G4 := ⟨Nat.sub x.rp x.rn, Nat.sub x.rn x.rp, Nat.sub x.ip x.im, Nat.sub x.im x.ip⟩
def adiff (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- `|re| + |im|`. -/
def gabs1 (x : G4) : Nat := Nat.add (adiff x.rp x.rn) (adiff x.ip x.im)

/-! ### Polynomials as lists -/

def ladd : List G4 → List G4 → List G4
  | [], Q => Q
  | a :: P, [] => a :: P
  | a :: P, b :: Q => gadd a b :: ladd P Q

def lsub : List G4 → List G4 → List G4
  | [], Q => Q.map gneg
  | a :: P, [] => a :: P
  | a :: P, b :: Q => gsub a b :: lsub P Q

def lmul (a : G4) (Q : List G4) : List G4 := Q.map (gmul a)
def lnsmul (k : Nat) (Q : List G4) : List G4 := Q.map (gnsmul k)

def conv : List G4 → List G4 → List G4
  | [], _ => []
  | a :: P, Q => ladd (lmul a Q) (G4.zero :: conv P Q)

/-- normalised product. -/
def nconv (P Q : List G4) : List G4 := (conv P Q).map gnorm

/-- reversed conjugate: `z ^ (n - 1) * conj (P z)` on the circle. -/
def rc (P : List G4) : List G4 := (P.map gconj).reverse

/-- `|H(z)|²` at offset `H.length - 1`. -/
def sqp (H : List G4) : List G4 := nconv H (rc H)

def shiftR (k : Nat) (P : List G4) : List G4 := List.replicate k G4.zero ++ P

def evens : List G4 → List G4
  | [] => []
  | [a] => [a]
  | a :: _ :: P => a :: evens P

/-- the doubling operator `(L h)(y) = ½ (h(y/2) + h(y/2 + 1/2))` on `(m, P)`. -/
def halve (m : Nat) (P : List G4) : Nat × List G4 :=
  bif Nat.beq (Nat.mod m 2) 0 then (Nat.div m 2, evens P)
  else (Nat.div (Nat.add m 1) 2, evens (G4.zero :: P))

/-- `(m, P) - (k, Q)` as a trigonometric polynomial. -/
def subOff (m : Nat) (P : List G4) (k : Nat) (Q : List G4) : Nat × List G4 :=
  bif Nat.ble k m then (m, lsub P (shiftR (Nat.sub m k) Q))
  else (k, lsub (shiftR (Nat.sub k m) P) Q)

def l1 : List G4 → Nat
  | [] => 0
  | a :: P => Nat.add (gabs1 a) (l1 P)

/-! ### Constants -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (n + 1) (fact n)

/-- number of Taylor terms of `exp (p z)`. -/
def NT : Nat := 21
def NN : Nat := 20
/-- `D = 2²²⁰ · 20!`. -/
def DD : Nat := Nat.mul (Nat.pow 2 220) (fact 20)
/-- `2⁻³⁹ D² = 2⁴⁰¹ · (20!)²`. -/
def CE : Nat := Nat.mul (Nat.pow 2 401) (Nat.mul (fact 20) (fact 20))
def TWO40 : Nat := Nat.pow 2 40
/-- number of Taylor terms of `exp (2b)`. -/
def KX : Nat := 32

/-! ### The exponential majorant -/

def gpow (q : G4) : Nat → G4
  | 0 => G4.one
  | j + 1 => gnorm (gmul (gpow q j) q)

/-- `2^(11 (20 - j)) · 20! / j!`. -/
def wt (j : Nat) : Nat := Nat.mul (Nat.pow 2 (Nat.mul 11 (Nat.sub 20 j))) (Nat.div (fact 20) (fact j))

/-- `q = t_x − i t_y`. -/
def qOf (tx ty : Z2) : G4 := ⟨tx.p, tx.n, ty.n, ty.p⟩

def spoly (tx ty : Z2) : List G4 := (List.range NT).map (fun j => gnsmul (wt j) (gpow (qOf tx ty) j))

/-- `D² E⁺` at offset `NN`. -/
def epoly (tx ty : Z2) : List G4 := ladd (sqp (spoly tx ty)) (shiftR NN [G4.ofNat CE])

/-- `d + |H|²` at offset `H.length - 1`. -/
def fpoly (d : Nat) (H : List G4) : List G4 := ladd (sqp H) (shiftR (Nat.sub H.length 1) [G4.ofNat d])

/-! ### Certificates -/

/-- `f = d + |H|²`. -/
structure FS where
  d : Nat
  H : List G4
deriving Inhabited

/-- `G = 2ᵉ (d + |H|²) + R`. -/
structure Sos where
  e : Nat
  d : Nat
  H : List G4
deriving Inhabited

structure Cert where
  t0 : Z2
  t1 : Z2
  t2 : Z2
  t3 : Z2
  bn : Nat
  bd : Nat
  m1 : Nat
  m2 : Nat
  f1 : FS
  f2 : FS
  g1 : Sos
  g2 : Sos
deriving Inhabited

/-- `L (E⁺_w F_b)` as `(offset, list)`. -/
def lprod (tx ty : Z2) (fb : FS) : Nat × List G4 :=
  halve (Nat.add NN (Nat.sub fb.H.length 1)) (nconv (epoly tx ty) (fpoly fb.d fb.H))

/-- `G = (m D²) F_a − 2⁴⁰ L (E⁺_w F_b)`. -/
def gpolyOf (mn : Nat) (fa : FS) (tx ty : Z2) (fb : FS) : Nat × List G4 :=
  let L := lprod tx ty fb
  subOff (Nat.sub fa.H.length 1) (lnsmul (Nat.mul mn (Nat.mul DD DD)) (fpoly fa.d fa.H)) L.1
    (lnsmul TWO40 L.2)

def sosOK (G : Nat × List G4) (s : Sos) : Bool :=
  let R := (subOff G.1 G.2 (Nat.sub s.H.length 1) (lnsmul (Nat.pow 2 s.e) (fpoly s.d s.H))).2
  Nat.ble 1 s.d && Nat.ble (Nat.mul 2 (l1 R)) (Nat.mul (Nat.pow 2 s.e) s.d)

def nsum : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (nsum l)

/-- `(2 bn)ⁱ bd^(31 − i) · 31! / i!`. -/
def lterm (bn bd i : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.pow (Nat.mul 2 bn) i) (Nat.pow bd (Nat.sub 31 i))) (Nat.div (fact 31) (fact i))

def lnum (bn bd : Nat) : Nat := nsum ((List.range KX).map (lterm bn bd))
def lden (bd : Nat) : Nat := Nat.mul (Nat.pow bd 31) (fact 31)

def logOK (m1 m2 bn bd : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.mul (Nat.pow (Nat.mul m1 m2) 100) (Nat.pow 2 67)) (Nat.pow (lden bd) 100))
    (Nat.mul (Nat.pow (lnum bn bd) 100) (Nat.pow 2 8000))

/-- `|t| ≤ 4 · 2¹⁰`. -/
def tauOK (tx ty : Z2) : Bool :=
  Nat.ble (Nat.add (Nat.mul (adiff tx.p tx.n) (adiff tx.p tx.n)) (Nat.mul (adiff ty.p ty.n) (adiff ty.p ty.n)))
    16777216

def checkCert (c : Cert) : Bool :=
  tauOK c.t0 c.t1 && tauOK c.t2 c.t3 && Nat.ble 1 c.f1.d && Nat.ble 1 c.f2.d &&
  Nat.ble 1 c.m1 && Nat.ble 1 c.m2 && Nat.ble 1 c.bd &&
  sosOK (gpolyOf c.m1 c.f1 c.t0 c.t1 c.f2) c.g1 &&
  sosOK (gpolyOf c.m2 c.f2 c.t2 c.t3 c.f1) c.g2 &&
  logOK c.m1 c.m2 c.bn c.bd

def allOK (l : List Cert) : Bool := l.all checkCert

theorem allOK_append {a b : List Cert} (ha : allOK a = true) (hb : allOK b = true) :
    allOK (a ++ b) = true := by
  simp only [allOK, List.all_append, Bool.and_eq_true] at *
  exact ⟨ha, hb⟩

end Goldbach.Linnik4.CW
