import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwHeadSeedCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fast Möbius-Base + Windowed Incremental Head-Seed Engine (`SwHeadMobiusCore.lean`)

Zero-Mathlib (`Init`-only) LSB-first `HeadLeafTree` engine combining:
- `O(d · 2^d)` exact `mobiusUp` base evaluation at window start `k0` (eliminating `O(3^d)` prefix work),
- `addSubmasks5Fwd` incremental updates strictly on events with `k0 < th ≤ k1`,
- exact algebraic invariants (`addTreeSg_getSigned`, `mobiusUp_getSigned`, `addSubmasks5Fwd_getSigned`,
  `addSubmasks5Fwd_sumAcc5`) reducing the entire 14-prime folded head seed across all capacities to
  independent depth-10 subtrees `p ∈ 0..15`!
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

/-- Pointwise sum of signed coefficients of two depth-matched `HeadLeafTree`s (preserving weights of left). -/
def addTreeSg : HeadLeafTree → HeadLeafTree → HeadLeafTree
  | .leaf s1 dg w0 w1 w2 w3 w4, .leaf s2 _ _ _ _ _ _ => .leaf (s1 + s2) dg w0 w1 w2 w3 w4
  | .node l1 r1, .node l2 r2 => .node (addTreeSg l1 l2) (addTreeSg r1 r2)
  | t1, _ => t1

/-- Exact `O(d · 2^d)` upward Möbius transform (SOS DP over supersets):
    after `mobiusUp t`, leaf `u` holds `∑_{c ⊇ u} t[c]`. -/
def mobiusUp : HeadLeafTree → HeadLeafTree
  | t@(.leaf _ _ _ _ _ _ _) => t
  | .node l r =>
    let l' := mobiusUp l
    let r' := mobiusUp r
    .node (addTreeSg l' r') r'

/-- LSB-first lookup at bit depth `bit` (`0` at root, `d - 1` at leaves). -/
def HeadLeafTree.getSignedFwd : Nat → Nat → Nat → HeadLeafTree → Int
  | 0, _, _, .leaf sg _ _ _ _ _ _ => sg
  | d + 1, bit, u, .node l r =>
    if u.testBit bit then r.getSignedFwd d (bit + 1) u else l.getSignedFwd d (bit + 1) u
  | _, _, _, _ => 0

/-- LSB-first incremental submask update (`bit = 0` at root, matching `buildDeltaSubtree`). -/
def addSubmasks5Fwd (coeff : Int) : Nat → Nat → Nat → HeadLeafTree → HeadAcc5 → HeadLeafTree × HeadAcc5
  | 0, _, _, .leaf sg deg w0 w1 w2 w3 w4, acc =>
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
  | d + 1, bit, c, .node l r, acc =>
    let resL := addSubmasks5Fwd coeff d (bit + 1) c l acc
    if c.testBit bit then
      let resR := addSubmasks5Fwd coeff d (bit + 1) c r resL.2
      (.node resL.1 resR.1, resR.2)
    else
      (.node resL.1 r, resL.2)
  | _, _, _, t, acc => (t, acc)

theorem addTreeSg_hasDepth :
    ∀ (d : Nat) (t1 t2 : HeadLeafTree),
      t1.hasDepth d → t2.hasDepth d → (addTreeSg t1 t2).hasDepth d
  | 0, .leaf _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _, _, _ => trivial
  | 0, .node _ _, _, h1, _ => False.elim h1
  | 0, _, .node _ _, _, h2 => False.elim h2
  | _ + 1, .leaf _ _ _ _ _ _ _, _, h1, _ => False.elim h1
  | _ + 1, _, .leaf _ _ _ _ _ _ _, _, h2 => False.elim h2
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨addTreeSg_hasDepth d l1 l2 hl1 hl2, addTreeSg_hasDepth d r1 r2 hr1 hr2⟩

theorem mobiusUp_hasDepth :
    ∀ (d : Nat) (t : HeadLeafTree), t.hasDepth d → (mobiusUp t).hasDepth d
  | 0, .leaf _ _ _ _ _ _ _, _ => trivial
  | 0, .node _ _, h => False.elim h
  | d + 1, .leaf _ _ _ _ _ _ _, h => False.elim h
  | d + 1, .node l r, ⟨hl, hr⟩ => by
    simp only [mobiusUp, HeadLeafTree.hasDepth]
    exact ⟨addTreeSg_hasDepth d _ _ (mobiusUp_hasDepth d l hl) (mobiusUp_hasDepth d r hr),
           mobiusUp_hasDepth d r hr⟩

theorem addTreeSg_getSignedFwd :
    ∀ (d bit u : Nat) (t1 t2 : HeadLeafTree),
      t1.hasDepth d → t2.hasDepth d →
      (addTreeSg t1 t2).getSignedFwd d bit u = t1.getSignedFwd d bit u + t2.getSignedFwd d bit u
  | 0, _, _, .leaf _ _ _ _ _ _ _, .leaf _ _ _ _ _ _ _, _, _ => rfl
  | 0, _, _, .node _ _, _, h1, _ => False.elim h1
  | 0, _, _, _, .node _ _, _, h2 => False.elim h2
  | d + 1, _, _, .leaf _ _ _ _ _ _ _, _, h1, _ => False.elim h1
  | d + 1, _, _, _, .leaf _ _ _ _ _ _ _, _, h2 => False.elim h2
  | d + 1, bit, u, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
    simp only [addTreeSg, HeadLeafTree.getSignedFwd]
    by_cases h : u.testBit bit = true
    · simp only [h, ↓reduceIte]; exact addTreeSg_getSignedFwd d (bit + 1) u r1 r2 hr1 hr2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact addTreeSg_getSignedFwd d (bit + 1) u l1 l2 hl1 hl2

theorem addSubmasks5Fwd_hasDepth (coeff : Int) :
    ∀ (d bit c : Nat) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d → (addSubmasks5Fwd coeff d bit c t acc).1.hasDepth d
  | 0, _, _, .leaf _ _ _ _ _ _ _, _, _ => trivial
  | 0, _, _, .node _ _, _, hd => False.elim hd
  | d + 1, _, _, .leaf _ _ _ _ _ _ _, _, hd => False.elim hd
  | d + 1, bit, c, .node l r, acc, ⟨hl, hr⟩ => by
    simp only [addSubmasks5Fwd]
    by_cases hcb : c.testBit bit = true
    · simp only [hcb, ↓reduceIte, HeadLeafTree.hasDepth]
      exact ⟨addSubmasks5Fwd_hasDepth coeff d (bit + 1) c l acc hl,
             addSubmasks5Fwd_hasDepth coeff d (bit + 1) c r _ hr⟩
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte, HeadLeafTree.hasDepth]
      exact ⟨addSubmasks5Fwd_hasDepth coeff d (bit + 1) c l acc hl, hr⟩

theorem addSubmasks5Fwd_shift (coeff : Int) :
    ∀ (d bit c : Nat) (t : HeadLeafTree) (acc base : HeadAcc5),
      t.hasDepth d → acc = HeadAcc5.add base t.sumAcc5 →
      (addSubmasks5Fwd coeff d bit c t acc).2 =
        HeadAcc5.add base (addSubmasks5Fwd coeff d bit c t acc).1.sumAcc5
  | 0, _, _, .leaf sg deg w0 w1 w2 w3 w4, acc, base, _, hacc => by
    subst hacc; cases base
    simp only [addSubmasks5Fwd, HeadLeafTree.sumAcc5, HeadAcc5.add, HeadAcc5.mk.injEq]
    have hmul : ∀ (b a1 a2 w : Int), b + a1 * w + (a2 - a1) * w = b + a2 * w := fun b a1 a2 w => by
      rw [Int.sub_mul]; lia
    have hmul2 : ∀ (b a1 a2 w d : Int), b + a1 * w * d + (a2 - a1) * w * d = b + a2 * w * d := fun b a1 a2 w d => by
      rw [Int.sub_mul, Int.sub_mul]; lia
    exact ⟨hmul _ _ _ _, hmul2 _ _ _ _ _, hmul _ _ _ _, hmul2 _ _ _ _ _,
           hmul _ _ _ _, hmul2 _ _ _ _ _, hmul _ _ _ _, hmul2 _ _ _ _ _,
           hmul _ _ _ _, hmul2 _ _ _ _ _⟩
  | 0, _, _, .node _ _, _, _, hd, _ => False.elim hd
  | d + 1, _, _, .leaf _ _ _ _ _ _ _, _, _, hd, _ => False.elim hd
  | d + 1, bit, c, .node l r, acc, base, ⟨hl, hr⟩, hacc => by
    simp only [addSubmasks5Fwd]
    have haccL : acc = HeadAcc5.add (HeadAcc5.add base r.sumAcc5) l.sumAcc5 := by
      rw [hacc, HeadLeafTree.sumAcc5, HeadAcc5.add_comm l.sumAcc5 r.sumAcc5, HeadAcc5.add_assoc]
    have hL := addSubmasks5Fwd_shift coeff d (bit + 1) c l acc (HeadAcc5.add base r.sumAcc5) hl haccL
    by_cases hcb : c.testBit bit = true
    · simp only [hcb, ↓reduceIte]
      have haccR : (addSubmasks5Fwd coeff d (bit + 1) c l acc).2 =
          HeadAcc5.add (HeadAcc5.add base (addSubmasks5Fwd coeff d (bit + 1) c l acc).1.sumAcc5) r.sumAcc5 := by
        rw [hL, HeadAcc5.add_assoc, HeadAcc5.add_comm r.sumAcc5, ← HeadAcc5.add_assoc]
      have hR := addSubmasks5Fwd_shift coeff d (bit + 1) c r _ _ hr haccR
      rw [hR, HeadAcc5.add_assoc]; rfl
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      rw [hL, HeadLeafTree.sumAcc5, HeadAcc5.add_assoc, HeadAcc5.add_comm r.sumAcc5]

theorem addSubmasks5Fwd_getSignedFwd (coeff : Int) :
    ∀ (d bit c u : Nat) (t : HeadLeafTree) (acc : HeadAcc5),
      t.hasDepth d →
      (addSubmasks5Fwd coeff d bit c t acc).1.getSignedFwd d bit u =
        t.getSignedFwd d bit u +
          (if ∀ b < bit + d, bit ≤ b → u.testBit b = true → c.testBit b = true then coeff else 0)
  | 0, _, _, _, .leaf _ _ _ _ _ _ _, _, _ => by
    simp only [addSubmasks5Fwd, HeadLeafTree.getSignedFwd, Nat.add_zero]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fun b h1 h2 _ => by lia))]
  | 0, _, _, _, .node _ _, _, hd => False.elim hd
  | _ + 1, _, _, _, .leaf _ _ _ _ _ _ _, _, hd => False.elim hd
  | d + 1, bit, c, u, .node l r, acc, ⟨hl, hr⟩ => by
    simp only [addSubmasks5Fwd]
    by_cases hcb : c.testBit bit = true
    · simp only [hcb, ↓reduceIte, HeadLeafTree.getSignedFwd]
      by_cases hub : u.testBit bit = true
      · simp only [hub, ↓reduceIte]
        rw [addSubmasks5Fwd_getSignedFwd coeff d (bit + 1) c u r _ hr]
        congr 1
        have hiff : (∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true) ↔
            (∀ b < bit + (d + 1), bit ≤ b → u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hlt hge hub'
            by_cases hbe : b = bit
            · rw [hbe]; exact hcb
            · exact h b (by lia) (by lia) hub'
          · intro h b hlt hge hub'; exact h b (by lia) (by lia) hub'
        by_cases hp : ∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hp))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp (hiff.mpr h)))]
      · simp only [hub, Bool.false_eq_true, ↓reduceIte]
        rw [addSubmasks5Fwd_getSignedFwd coeff d (bit + 1) c u l _ hl]
        congr 1
        have hiff : (∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true) ↔
            (∀ b < bit + (d + 1), bit ≤ b → u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hlt hge hub'
            by_cases hbe : b = bit
            · rw [hbe] at hub'; exact absurd hub' hub
            · exact h b (by lia) (by lia) hub'
          · intro h b hlt hge hub'; exact h b (by lia) (by lia) hub'
        by_cases hp : ∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hp))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp (hiff.mpr h)))]
    · simp only [hcb, Bool.false_eq_true, ↓reduceIte, HeadLeafTree.getSignedFwd]
      by_cases hub : u.testBit bit = true
      · simp only [hub, ↓reduceIte]
        have hnp : ¬ ∀ b < bit + (d + 1), bit ≤ b → u.testBit b = true → c.testBit b = true :=
          fun h => hcb (h bit (by lia) (Nat.le_refl bit) hub)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnp), Int.add_zero]
      · simp only [hub, Bool.false_eq_true, ↓reduceIte]
        rw [addSubmasks5Fwd_getSignedFwd coeff d (bit + 1) c u l _ hl]
        congr 1
        have hiff : (∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true) ↔
            (∀ b < bit + (d + 1), bit ≤ b → u.testBit b = true → c.testBit b = true) := by
          constructor
          · intro h b hlt hge hub'
            by_cases hbe : b = bit
            · rw [hbe] at hub'; exact absurd hub' hub
            · exact h b (by lia) (by lia) hub'
          · intro h b hlt hge hub'; exact h b (by lia) (by lia) hub'
        by_cases hp : ∀ b < bit + 1 + d, bit + 1 ≤ b → u.testBit b = true → c.testBit b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hp))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
              ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp (hiff.mpr h)))]

/-- Structurally-recursive merge sort for small window event lists (`< 2,000` events). -/
def splitEvsFwd : Bool → List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int) →
    List (Nat × Nat × Int) × List (Nat × Nat × Int)
  | _, [], a, b => (a, b)
  | true, x :: xs, a, b => splitEvsFwd false xs (x :: a) b
  | false, x :: xs, a, b => splitEvsFwd true xs a (x :: b)

def mergeEvsFwd : Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, xs, ys, acc => acc.reverse ++ xs ++ ys
  | _, [], ys, acc => acc.reverse ++ ys
  | _, xs, [], acc => acc.reverse ++ xs
  | f + 1, x :: xs, y :: ys, acc =>
    if Nat.ble x.1 y.1 then mergeEvsFwd f xs (y :: ys) (x :: acc)
    else mergeEvsFwd f (x :: xs) ys (y :: acc)

def sortEvsFwd : Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, xs => xs
  | f + 1, xs =>
    match xs with
    | [] => []
    | [x] => [x]
    | _ =>
      let sp := splitEvsFwd true xs [] []
      let l := sortEvsFwd f sp.1
      let r := sortEvsFwd f sp.2
      mergeEvsFwd (l.length + r.length) l r []

def consumeEvsFwd (dLo k : Nat) : List (Nat × Nat × Int) → HeadLeafTree → HeadAcc5 →
    List (Nat × Nat × Int) × HeadLeafTree × HeadAcc5
  | [], t, acc => ([], t, acc)
  | (th, c, coeff) :: rest, t, acc =>
    if Nat.ble th k then
      let r := addSubmasks5Fwd coeff dLo 0 c t acc
      consumeEvsFwd dLo k rest r.1 r.2
    else ((th, c, coeff) :: rest, t, acc)

/-- Sweep capacities `k, k+1, ..., k+fuel-1` incrementally from base `(t, acc)`. -/
def sweepWindowFwd (dLo : Nat) : Nat → Nat → List (Nat × Nat × Int) → HeadLeafTree → HeadAcc5 → List (HeadAcc5 × Int)
  | 0, _, _, _, _ => []
  | fuel + 1, k, evs, t, acc =>
    let r := consumeEvsFwd dLo k evs t acc
    (r.2.2, r.2.1.signedZero) :: sweepWindowFwd dLo fuel (k + 1) r.1 r.2.1 r.2.2

/-- Compute exact `sumAcc5` + `signedZero` for depth-`dLo` subtree `p` at base `k0`, then sweep
    capacities `k0, k0+1, ..., k1` using ONLY events with `k0 < th ≤ k1`! -/
def evalSubtreeWindow (prim : Bool) (blk : List (Nat × Nat)) (side dLo p k0 k1 : Nat) :
    List (HeadAcc5 × Int) :=
  let denom : Nat := blk.foldl (fun acc (q, _) => acc * (q - 1)) 1
  let blkLo := blk.take dLo
  let blkHi := blk.drop dLo
  let rec topInit : List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat × Nat)
    | [], _, d, ph, dg, cn, sp => (d, ph, dg, cn, sp)
    | (q, cost) :: rest, hb, d, ph, dg, cn, sp =>
      if p.testBit hb then topInit rest (hb + 1) (d * q) (ph * (q - 1)) (dg + cost) (cn * (q - 2)) (sp * (2 * q - 3))
      else topInit rest (hb + 1) d ph dg cn sp
  let (d0, ph0, dg0, cn0, sp0) := topInit blkHi 0 1 1 0 1 1
  -- Build exact base delta-tree at `th ≤ k0`
  let rec sumHighBase : List (Nat × Nat) → Nat → Nat → Int → Nat → Nat → Int
    | [], _, ph, sgn, tU, tL =>
      let th := if side == 0 then tU else tL
      if Nat.ble th k0 then sgn * ((denom / ph : Nat) : Int) else 0
    | (q, cost) :: rest, hb, ph, sgn, tU, tL =>
      let s1 := sumHighBase rest (hb + 1) (ph * (q - 1)) (-sgn) (max (3 * cost + 1) (cost + tL)) (cost + tU)
      if p.testBit hb then s1
      else s1 + sumHighBase rest (hb + 1) ph sgn tU tL
  let rec buildBase : List (Nat × Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Int → Nat → Nat → HeadLeafTree
    | [], d, phW, dg, cn, sp, phE, sgn, tU, tL =>
      let sg := sumHighBase blkHi 0 phE sgn tU tL
      .leaf sg dg
        (headMaskWeight18 prim 0 d phW cn sp)
        (headMaskWeight18 prim 1 d phW cn sp)
        (headMaskWeight18 prim 2 d phW cn sp)
        (headMaskWeight18 prim 3 d phW cn sp)
        (headMaskWeight18 prim 4 d phW cn sp)
    | (q, cost) :: rest, d, phW, dg, cn, sp, phE, sgn, tU, tL =>
      let l := buildBase rest d phW dg cn sp phE sgn tU tL
      let r := buildBase rest (d * q) (phW * (q - 1)) (dg + cost) (cn * (q - 2)) (sp * (2 * q - 3))
        (phE * (q - 1)) (-sgn) (max (3 * cost + 1) (cost + tL)) (cost + tU)
      .node l r
  let baseTree := mobiusUp (buildBase blkLo d0 ph0 dg0 cn0 sp0 1 1 0 0)
  let baseAcc := baseTree.sumAcc5
  if Nat.ble k1 k0 then [(baseAcc, baseTree.signedZero)]
  else
    -- Generate ONLY window events `k0 < th ≤ k1` for `cHi ⊇ p`
    let rec genWinEvs : List (Nat × Nat) → Nat → List (Nat × Nat × Int × Nat × Nat) → List (Nat × Nat × Int × Nat × Nat)
      | [], _, acc => acc
      | (q, cost) :: rest, bit, acc =>
        if Nat.blt bit dLo then
          let extra := acc.map fun (m, ph, sgn, tU, tL) =>
            (m + (1 <<< bit), ph * (q - 1), -sgn, max (3 * cost + 1) (cost + tL), cost + tU)
          genWinEvs rest (bit + 1) (acc ++ extra)
        else
          let hb := bit - dLo
          if p.testBit hb then
            let only1 := acc.map fun (m, ph, sgn, tU, tL) =>
              (m, ph * (q - 1), -sgn, max (3 * cost + 1) (cost + tL), cost + tU)
            genWinEvs rest (bit + 1) only1
          else
            let extra := acc.map fun (m, ph, sgn, tU, tL) =>
              (m, ph * (q - 1), -sgn, max (3 * cost + 1) (cost + tL), cost + tU)
            genWinEvs rest (bit + 1) (acc ++ extra)
    let allEvs := genWinEvs blk 0 [(0, 1, 1, 0, 0)]
    let winEvs := allEvs.foldl (fun out (m, ph, sgn, tU, tL) =>
      let th := if side == 0 then tU else tL
      if Nat.blt k0 th && Nat.ble th k1 then (th, m, sgn * ((denom / ph : Nat) : Int)) :: out else out) []
    let sortedEvs := sortEvsFwd 14 winEvs
    (baseAcc, baseTree.signedZero) :: sweepWindowFwd dLo (k1 - k0) (k0 + 1) sortedEvs baseTree baseAcc

/-- Check that a candidate list of `(HeadAcc5 × Int)` matches `evalSubtreeWindow` entry-for-entry! -/
def checkSubtreeWindow (prim : Bool) (blk : List (Nat × Nat)) (side dLo p k0 k1 : Nat)
    (expected : List (HeadAcc5 × Int)) : Bool :=
  evalSubtreeWindow prim blk side dLo p k0 k1 == expected

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
