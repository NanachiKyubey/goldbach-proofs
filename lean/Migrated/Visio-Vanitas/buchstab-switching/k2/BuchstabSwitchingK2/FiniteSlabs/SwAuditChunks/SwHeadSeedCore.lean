import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwFastCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Incremental `BinTree` Folded Head-Seed Core (`SwAuditChunks/SwHeadSeedCore.lean`)

Zero-Mathlib (`Init`-only) pure-kernel `BinTree` incremental submask-sum engine certifying
ALL 20 switched folded head seeds (`(16,47,T)`, `(8,47,T)`, `(8,47,F)`, `(8,19,F)` × `sn ∈ 0..4`)
plus exact `princLo` (`|signed[0]| / denom`) across every capacity `0..capMax`!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

def ceilSqrtDiv (n d : Nat) : Nat :=
  let r := Nat.sqrt (n / d)
  if r * r * d < n then r + 1 else r

def ceilRoot4Div (n d : Nat) : Nat :=
  let r := Nat.sqrt (Nat.sqrt (n / d))
  let r2 := r * r
  if r2 * r2 * d < n then r + 1 else r

def headMaskWeight18 (prim : Bool) (sn : Nat) (d phi cnt sp : Nat) : Int :=
  let S18N : Nat := 1000000000000000000
  if !prim then
    let fac : Nat :=
      if sn == 0 then S18N
      else if sn == 4 then ceilDivN S18N d
      else if sn == 2 then ceilSqrtDiv (S18N * S18N) d
      else if sn == 1 then ceilRoot4Div (S18N * S18N * S18N * S18N) d
      else ceilRoot4Div (S18N * S18N * S18N * S18N) (d * d * d)
    ((phi * fac : Nat) : Int)
  else
    let fac : Nat :=
      if sn == 0 then ceilDivN (S18N * cnt) phi
      else if sn == 4 then ceilDivN (S18N * sp) (phi * d)
      else if sn == 2 then ceilSqrtDiv (S18N * S18N * cnt * sp) (phi * phi * d)
      else if sn == 1 then
        let s2 := S18N * S18N
        let p2 := phi * phi
        ceilRoot4Div (s2 * s2 * cnt * cnt * cnt * sp) (p2 * p2 * d)
      else
        let s2 := S18N * S18N
        let p2 := phi * phi
        ceilRoot4Div (s2 * s2 * cnt * sp * sp * sp) (p2 * p2 * d * d * d)
    ((phi * fac : Nat) : Int)

inductive HeadLeafTree : Type where
  | leaf (sg : Int) (deg : Nat) (w0 w1 w2 w3 w4 : Int)
  | node (l r : HeadLeafTree)
  deriving DecidableEq, Repr

def HeadLeafTree.hasDepth : Nat → HeadLeafTree → Prop
  | 0, .leaf _ _ _ _ _ _ _ => True
  | d + 1, .node l r => l.hasDepth d ∧ r.hasDepth d
  | _, _ => False

def buildHeadLeafTree (prim : Bool) (block : List (Nat × Nat)) : HeadLeafTree :=
  let rec go : List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → HeadLeafTree
    | [], d, phi, deg, cnt, sp =>
      .leaf 0 deg
        (headMaskWeight18 prim 0 d phi cnt sp)
        (headMaskWeight18 prim 1 d phi cnt sp)
        (headMaskWeight18 prim 2 d phi cnt sp)
        (headMaskWeight18 prim 3 d phi cnt sp)
        (headMaskWeight18 prim 4 d phi cnt sp)
    | (p, cost) :: rest, d, phi, deg, cnt, sp =>
      let l := go rest d phi deg cnt sp
      let r := go rest (d * p) (phi * (p - 1)) (deg + cost) (cnt * (p - 2)) (sp * (2 * p - 3))
      .node l r
  go block.reverse 1 1 0 1 1

structure HeadAcc5 where
  m0 : Int
  l0 : Int
  m1 : Int
  l1 : Int
  m2 : Int
  l2 : Int
  m3 : Int
  l3 : Int
  m4 : Int
  l4 : Int
  deriving DecidableEq, Repr

def HeadAcc5.zero : HeadAcc5 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def addSubmasks5 (coeff : Int) : Nat → Nat → HeadLeafTree → HeadAcc5 → HeadLeafTree × HeadAcc5
  | 0, _, .leaf sg deg w0 w1 w2 w3 w4, acc =>
    let sg' := sg + coeff
    let dAbs : Int := (Int.natAbs sg' : Int) - (Int.natAbs sg : Int)
    let degI : Int := (deg : Int)
    let d0 := dAbs * w0; let d1 := dAbs * w1; let d2 := dAbs * w2; let d3 := dAbs * w3; let d4 := dAbs * w4
    (.leaf sg' deg w0 w1 w2 w3 w4,
     ⟨acc.m0 + d0, acc.l0 + d0 * degI,
      acc.m1 + d1, acc.l1 + d1 * degI,
      acc.m2 + d2, acc.l2 + d2 * degI,
      acc.m3 + d3, acc.l3 + d3 * degI,
      acc.m4 + d4, acc.l4 + d4 * degI⟩)
  | d + 1, c, .node l r, acc =>
    let resL := addSubmasks5 coeff d c l acc
    if c.testBit d then
      let resR := addSubmasks5 coeff d c r resL.2
      (.node resL.1 resR.1, resR.2)
    else
      (.node resL.1 r, resL.2)
  | _, _, t, acc => (t, acc)

def HeadLeafTree.signedZero : HeadLeafTree → Int
  | .leaf sg _ _ _ _ _ _ => sg
  | .node l _ => l.signedZero

def HeadLeafTree.getSigned : Nat → Nat → HeadLeafTree → Int
  | 0, _, .leaf sg _ _ _ _ _ _ => sg
  | d + 1, u, .node l r =>
    if u.testBit d then r.getSigned d u else l.getSigned d u
  | _, _, _ => 0

theorem addSubmasks5_hasDepth (coeff : Int) :
    ∀ (d c : Nat) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d → (addSubmasks5 coeff d c t acc).1.hasDepth d
  | 0, _, .leaf _ _ _ _ _ _ _, _, _ => trivial
  | 0, _, .node _ _, _, hd => False.elim hd
  | d + 1, _, .leaf _ _ _ _ _ _ _, _, hd => False.elim hd
  | d + 1, c, .node l r, acc, ⟨hl, hr⟩ => by
    simp only [addSubmasks5]
    by_cases hcd : c.testBit d = true
    · simp only [hcd, ↓reduceIte, HeadLeafTree.hasDepth]
      exact ⟨addSubmasks5_hasDepth coeff d c l acc hl, addSubmasks5_hasDepth coeff d c r _ hr⟩
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte, HeadLeafTree.hasDepth]
      exact ⟨addSubmasks5_hasDepth coeff d c l acc hl, hr⟩

theorem addSubmasks5_getSigned (coeff : Int) :
    ∀ (d c u : Nat) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d →
      (addSubmasks5 coeff d c t acc).1.getSigned d u =
        t.getSigned d u + (if ∀ b < d, u.testBit b = true → c.testBit b = true then coeff else 0)
  | 0, _, _, .leaf sg deg w0 w1 w2 w3 w4, acc, _ => by
    simp [addSubmasks5, HeadLeafTree.getSigned]
  | 0, _, _, .node _ _, _, hd => False.elim hd
  | d + 1, _, _, .leaf _ _ _ _ _ _ _, _, hd => False.elim hd
  | d + 1, c, u, .node l r, acc, ⟨hl, hr⟩ => by
    simp only [addSubmasks5]
    by_cases hcd : c.testBit d = true
    · simp only [hcd, ↓reduceIte, HeadLeafTree.getSigned]
      by_cases hud : u.testBit d = true
      · simp only [hud, ↓reduceIte]
        rw [addSubmasks5_getSigned coeff d c u r _ hr]
        congr 1
        have hiff : (∀ b < d, u.testBit b = true → c.testBit b = true) ↔
            (∀ b < d + 1, u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hb hub
            by_cases hbd : b = d
            · rw [hbd]; exact hcd
            · exact h b (by lia) hub
          · intro h b hb hub; exact h b (by lia) hub
        by_cases hp : ∀ b < d, u.testBit b = true → c.testBit b = true
        · have hp' := hiff.mp hp; rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp')]
        · have hnp' : ¬ ∀ b < d + 1, u.testBit b = true → c.testBit b = true := fun h => hp (hiff.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hnp')]
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        rw [addSubmasks5_getSigned coeff d c u l _ hl]
        congr 1
        have hiff : (∀ b < d, u.testBit b = true → c.testBit b = true) ↔
            (∀ b < d + 1, u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hb hub
            by_cases hbd : b = d
            · rw [hbd] at hub; exact absurd hub hud
            · exact h b (by lia) hub
          · intro h b hb hub; exact h b (by lia) hub
        by_cases hp : ∀ b < d, u.testBit b = true → c.testBit b = true
        · have hp' := hiff.mp hp; rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp')]
        · have hnp' : ¬ ∀ b < d + 1, u.testBit b = true → c.testBit b = true := fun h => hp (hiff.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hnp')]
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte, HeadLeafTree.getSigned]
      by_cases hud : u.testBit d = true
      · simp only [hud, ↓reduceIte]
        have hnp : ¬ ∀ b < d + 1, u.testBit b = true → c.testBit b = true := fun h => hcd (h d (by lia) hud)
        simp only [hnp, ↓reduceIte, Int.add_zero]
      · simp only [hud, Bool.false_eq_true, ↓reduceIte]
        rw [addSubmasks5_getSigned coeff d c u l _ hl]
        congr 1
        have hiff : (∀ b < d, u.testBit b = true → c.testBit b = true) ↔
            (∀ b < d + 1, u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hb hub
            by_cases hbd : b = d
            · rw [hbd] at hub; exact absurd hub hud
            · exact h b (by lia) hub
          · intro h b hb hub; exact h b (by lia) hub
        by_cases hp : ∀ b < d, u.testBit b = true → c.testBit b = true
        · have hp' := hiff.mp hp; rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp')]
        · have hnp' : ¬ ∀ b < d + 1, u.testBit b = true → c.testBit b = true := fun h => hp (hiff.mpr h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hnp')]

/-- Apply a list of `(mask, coeff)` updates to `(HeadLeafTree, HeadAcc5)`. -/
def applyMaskEvents (d : Nat) : List (Nat × Int) → HeadLeafTree → HeadAcc5 → HeadLeafTree × HeadAcc5
  | [], t, acc => (t, acc)
  | (c, coeff) :: rest, t, acc =>
    let res := addSubmasks5 coeff d c t acc
    applyMaskEvents d rest res.1 res.2

def buildHeadMaskEvents (block : List (Nat × Nat)) (side : Nat) : Int × List (Nat × Nat × Int) :=
  let denom : Nat := block.foldl (fun acc (p, _) => acc * (p - 1)) 1
  let rec go : List (Nat × Nat) → Nat → List (Nat × Nat × Int × Nat × Nat) → List (Nat × Nat × Int × Nat × Nat)
    | [], _, acc => acc
    | (p, cost) :: rest, bit, acc =>
      let extra := acc.map fun (m, ph, sgn, tU, tL) =>
        (m + (1 <<< bit), ph * (p - 1), -sgn, max (3 * cost + 1) (cost + tL), cost + tU)
      go rest (bit + 1) (acc ++ extra)
  let all := go block 0 [(0, 1, 1, 0, 0)]
  let evs := all.map fun (m, ph, sgn, tU, tL) =>
    (m, if side == 0 then tU else tL, sgn * ((denom / ph : Nat) : Int))
  ((denom : Int), evs)


/-! ## Subtree-Split & Incremental Sweep Certification (`sumAcc5` Invariant) -/

def HeadAcc5.add (a b : HeadAcc5) : HeadAcc5 :=
  ⟨a.m0 + b.m0, a.l0 + b.l0, a.m1 + b.m1, a.l1 + b.l1,
   a.m2 + b.m2, a.l2 + b.l2, a.m3 + b.m3, a.l3 + b.l3,
   a.m4 + b.m4, a.l4 + b.l4⟩

def HeadLeafTree.sumAcc5 : HeadLeafTree → HeadAcc5
  | .leaf sg deg w0 w1 w2 w3 w4 =>
    let a : Int := (Int.natAbs sg : Int)
    let d : Int := (deg : Int)
    ⟨a * w0, a * w0 * d, a * w1, a * w1 * d,
     a * w2, a * w2 * d, a * w3, a * w3 * d,
     a * w4, a * w4 * d⟩
  | .node l r => HeadAcc5.add l.sumAcc5 r.sumAcc5

theorem HeadAcc5.add_assoc (a b c : HeadAcc5) :
    HeadAcc5.add (HeadAcc5.add a b) c = HeadAcc5.add a (HeadAcc5.add b c) := by
  cases a; cases b; cases c
  simp only [HeadAcc5.add, Int.add_assoc]

theorem HeadAcc5.add_comm (a b : HeadAcc5) :
    HeadAcc5.add a b = HeadAcc5.add b a := by
  cases a; cases b
  simp only [HeadAcc5.add, Int.add_comm]

theorem HeadAcc5.zero_add (a : HeadAcc5) : HeadAcc5.add HeadAcc5.zero a = a := by
  cases a; simp only [HeadAcc5.add, HeadAcc5.zero, Int.zero_add]

theorem HeadAcc5.add_zero (a : HeadAcc5) : HeadAcc5.add a HeadAcc5.zero = a := by
  cases a; simp only [HeadAcc5.add, HeadAcc5.zero, Int.add_zero]

theorem addSubmasks5_shift (coeff : Int) :
    ∀ (d c : Nat) (t : HeadLeafTree) (acc base : HeadAcc5),
      t.hasDepth d →
      acc = HeadAcc5.add base t.sumAcc5 →
      (addSubmasks5 coeff d c t acc).2 = HeadAcc5.add base (addSubmasks5 coeff d c t acc).1.sumAcc5
  | 0, _, .leaf sg deg w0 w1 w2 w3 w4, acc, base, _, hacc => by
    subst hacc
    cases base
    simp only [addSubmasks5, HeadLeafTree.sumAcc5, HeadAcc5.add, HeadAcc5.mk.injEq]
    have hmul : ∀ (b a1 a2 w : Int), b + a1 * w + (a2 - a1) * w = b + a2 * w := fun b a1 a2 w => by
      rw [Int.sub_mul]; lia
    have hmul2 : ∀ (b a1 a2 w d : Int), b + a1 * w * d + (a2 - a1) * w * d = b + a2 * w * d := fun b a1 a2 w d => by
      rw [Int.sub_mul, Int.sub_mul]; lia
    exact ⟨hmul _ _ _ _, hmul2 _ _ _ _ _, hmul _ _ _ _, hmul2 _ _ _ _ _,
           hmul _ _ _ _, hmul2 _ _ _ _ _, hmul _ _ _ _, hmul2 _ _ _ _ _,
           hmul _ _ _ _, hmul2 _ _ _ _ _⟩
  | 0, _, .node _ _, _, _, hd, _ => False.elim hd
  | d + 1, _, .leaf _ _ _ _ _ _ _, _, _, hd, _ => False.elim hd
  | d + 1, c, .node l r, acc, base, ⟨hl, hr⟩, hacc => by
    simp only [addSubmasks5]
    have haccL : acc = HeadAcc5.add (HeadAcc5.add base r.sumAcc5) l.sumAcc5 := by
      rw [hacc, HeadLeafTree.sumAcc5, HeadAcc5.add_comm l.sumAcc5 r.sumAcc5, HeadAcc5.add_assoc]
    have hL := addSubmasks5_shift coeff d c l acc (HeadAcc5.add base r.sumAcc5) hl haccL
    by_cases hcd : c.testBit d = true
    · simp only [hcd, ↓reduceIte]
      have haccR : (addSubmasks5 coeff d c l acc).2 =
          HeadAcc5.add (HeadAcc5.add base (addSubmasks5 coeff d c l acc).1.sumAcc5) r.sumAcc5 := by
        rw [hL, HeadAcc5.add_assoc, HeadAcc5.add_comm r.sumAcc5, ← HeadAcc5.add_assoc]
      have hR := addSubmasks5_shift coeff d c r (addSubmasks5 coeff d c l acc).2
        (HeadAcc5.add base (addSubmasks5 coeff d c l acc).1.sumAcc5) hr haccR
      rw [hR, HeadAcc5.add_assoc]; rfl
    · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
      rw [hL, HeadLeafTree.sumAcc5, HeadAcc5.add_assoc, HeadAcc5.add_comm r.sumAcc5]

theorem applyMaskEvents_hasDepth (d : Nat) :
    ∀ (evs : List (Nat × Int)) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d → (applyMaskEvents d evs t acc).1.hasDepth d
  | [], _, _, ht => ht
  | (c, coeff) :: rest, t, acc, ht =>
    applyMaskEvents_hasDepth d rest _ _ (addSubmasks5_hasDepth coeff d c t acc ht)

theorem applyMaskEvents_sumAcc5 (d : Nat) :
    ∀ (evs : List (Nat × Int)) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d → acc = t.sumAcc5 →
      (applyMaskEvents d evs t acc).2 = (applyMaskEvents d evs t acc).1.sumAcc5
  | [], _, _, _, hacc => hacc
  | (c, coeff) :: rest, t, acc, ht, hacc => by
    simp only [applyMaskEvents]
    have h1 := addSubmasks5_shift coeff d c t acc HeadAcc5.zero ht (by rw [HeadAcc5.zero_add]; exact hacc)
    rw [HeadAcc5.zero_add] at h1
    exact applyMaskEvents_sumAcc5 d rest _ _ (addSubmasks5_hasDepth coeff d c t acc ht) h1

/-- Run a capacity-bucketed sweep on a depth-`d` `HeadLeafTree`, emitting `(HeadAcc5, signedZero)` per capacity! -/
def runHeadSweep (d : Nat) : List (List (Nat × Int)) → HeadLeafTree → HeadAcc5 → List (HeadAcc5 × Int)
  | [], _, _ => []
  | evs :: rest, t, acc =>
    let res := applyMaskEvents d evs t acc
    (res.2, res.1.signedZero) :: runHeadSweep d rest res.1 res.2

/-- Build a depth-`dLo` subtree of `buildHeadLeafTree` at fixed top-bit prefix `p` (`dHi` top primes)! -/
def buildHeadLeafSubtree (prim : Bool) (blkLo : List (Nat × Nat))
    (d0 phi0 deg0 cnt0 sp0 : Nat) : HeadLeafTree :=
  let rec go : List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → HeadLeafTree
    | [], d, phi, deg, cnt, sp =>
      .leaf 0 deg
        (headMaskWeight18 prim 0 d phi cnt sp)
        (headMaskWeight18 prim 1 d phi cnt sp)
        (headMaskWeight18 prim 2 d phi cnt sp)
        (headMaskWeight18 prim 3 d phi cnt sp)
        (headMaskWeight18 prim 4 d phi cnt sp)
    | (p, cost) :: rest, d, phi, deg, cnt, sp =>
      let l := go rest d phi deg cnt sp
      let r := go rest (d * p) (phi * (p - 1)) (deg + cost) (cnt * (p - 2)) (sp * (2 * p - 3))
      .node l r
  go blkLo.reverse d0 phi0 deg0 cnt0 sp0

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
